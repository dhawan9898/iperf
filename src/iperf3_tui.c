/*
 * iperf3-tui: an interactive terminal front end for iperf3 that behaves like
 * a traffic / packet generator console.
 *
 * Design notes
 * ------------
 *  - The UI is plain ncurses (wide-character build) so it runs over SSH on
 *    any box that can run iperf3.
 *  - Tests are executed by spawning the iperf3 binary with --json-stream and
 *    parsing the line-delimited JSON events ("start", "interval", "end",
 *    "error").  Running iperf3 out of process keeps libiperf's process-wide
 *    state (signal handlers, exit paths, globals) away from the UI and lets a
 *    test be aborted with SIGINT exactly like an interactive user would.
 *  - cJSON and the unit parsers are reused from libiperf.
 *
 * Copyright (c) 2026, The Regents of the University of California,
 * through Lawrence Berkeley National Laboratory (subject to receipt of any
 * required approvals from the U.S. Dept. of Energy).  All rights reserved.
 *
 * This code is distributed under a BSD style license, see the LICENSE file
 * for complete information.
 */

#include "iperf_config.h"

#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <getopt.h>
#include <limits.h>
#include <langinfo.h>
#include <locale.h>
#include <math.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/time.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#if defined(HAVE_NCURSESW_CURSES_H)
#include <ncursesw/curses.h>
#elif defined(HAVE_NCURSESW_H)
#include <ncursesw.h>
#elif defined(HAVE_NCURSES_CURSES_H)
#include <ncurses/curses.h>
#elif defined(HAVE_NCURSES_H)
#include <ncurses.h>
#else
#include <curses.h>
#endif

#include "cjson.h"

#define TUI_VERSION      "0.1.0"
#define MIN_COLS         100
#define MIN_ROWS         30
#define HIST_LEN         1024
#define LOG_LEN          256
#define MAX_STREAMS      128
#define MAX_ARGS         96
#define VAL_LEN          256

/* ------------------------------------------------------------------------ */
/* Colors                                                                   */
/* ------------------------------------------------------------------------ */

enum {
    C_TITLE = 1, C_SECTION, C_LABEL, C_VALUE, C_SEL, C_DIM, C_OK, C_WARN,
    C_ERR, C_TX, C_RX, C_BORDER, C_KEY, C_CMD
};

static int has_colors_ok;

static void
init_colors(void)
{
    if (!has_colors())
        return;
    start_color();
    use_default_colors();
    has_colors_ok = 1;
    init_pair(C_TITLE,   COLOR_BLACK,  COLOR_CYAN);
    init_pair(C_SECTION, COLOR_CYAN,   -1);
    init_pair(C_LABEL,   -1,           -1);
    init_pair(C_VALUE,   COLOR_YELLOW, -1);
    init_pair(C_SEL,     COLOR_BLACK,  COLOR_YELLOW);
    init_pair(C_DIM,     COLOR_BLUE,   -1);
    init_pair(C_OK,      COLOR_GREEN,  -1);
    init_pair(C_WARN,    COLOR_YELLOW, -1);
    init_pair(C_ERR,     COLOR_RED,    -1);
    init_pair(C_TX,      COLOR_GREEN,  -1);
    init_pair(C_RX,      COLOR_CYAN,   -1);
    init_pair(C_BORDER,  COLOR_BLUE,   -1);
    init_pair(C_KEY,     COLOR_BLACK,  COLOR_WHITE);
    init_pair(C_CMD,     COLOR_MAGENTA, -1);
}

#define CP(x) (has_colors_ok ? COLOR_PAIR(x) : 0)

/* Glyphs: Unicode when the locale is UTF-8, plain ASCII otherwise. */
static int utf8;
static const char *G_TL, *G_TR, *G_BL, *G_BR, *G_H, *G_V, *G_SEC, *G_L, *G_R, *G_UP, *G_DN,
                  *G_FULL, *G_LIGHT, *G_DOT;
static const char *blocks[9];

static void
init_glyphs(void)
{
    static const char *ub[9] = { " ", "\xe2\x96\x81", "\xe2\x96\x82", "\xe2\x96\x83", "\xe2\x96\x84",
                                 "\xe2\x96\x85", "\xe2\x96\x86", "\xe2\x96\x87", "\xe2\x96\x88" };
    static const char *ab[9] = { " ", ".", ".", "_", "_", "o", "o", "#", "#" };
    const char *cs = nl_langinfo(CODESET);
    int i;

    utf8 = cs && (strcasecmp(cs, "UTF-8") == 0 || strcasecmp(cs, "utf8") == 0);
    G_TL = utf8 ? "\xe2\x95\xad" : "+";  G_TR = utf8 ? "\xe2\x95\xae" : "+";
    G_BL = utf8 ? "\xe2\x95\xb0" : "+";  G_BR = utf8 ? "\xe2\x95\xaf" : "+";
    G_H  = utf8 ? "\xe2\x94\x80" : "-";  G_V  = utf8 ? "\xe2\x94\x82" : "|";
    G_SEC = utf8 ? "\xe2\x96\xb8" : ">"; G_L = utf8 ? "\xe2\x97\x82" : "<";
    G_R  = utf8 ? "\xe2\x96\xb8" : ">";  G_UP = utf8 ? "\xe2\x96\xb2" : "^";
    G_DN = utf8 ? "\xe2\x96\xbc" : "v";  G_FULL = utf8 ? "\xe2\x96\x88" : "#";
    G_LIGHT = utf8 ? "\xe2\x96\x91" : ".";  G_DOT = utf8 ? "\xe2\x80\xa2" : "-";
    for (i = 0; i < 9; i++)
        blocks[i] = utf8 ? ub[i] : ab[i];
}

/* ------------------------------------------------------------------------ */
/* Configuration form                                                        */
/* ------------------------------------------------------------------------ */

typedef enum { FT_SECTION, FT_TEXT, FT_INT, FT_CHOICE, FT_BOOL } ftype_t;

enum { PROTO_TCP, PROTO_UDP, PROTO_SCTP };
enum { DIR_UP, DIR_DOWN, DIR_BIDIR };
enum { LIM_TIME, LIM_BYTES, LIM_BLOCKS };
enum { PL_RANDOM, PL_ASCII, PL_ZEROS, PL_ONES, PL_ALT, PL_HEX, PL_TEXT, PL_FILE };

static const char *ch_ipver[]   = { "Any", "IPv4 only", "IPv6 only" };
static const char *ch_proto[]   = { "TCP", "UDP", "SCTP" };
static const char *ch_dir[]     = { "Upload (C->S)", "Download (S->C)", "Bidirectional" };
static const char *ch_limit[]   = { "Time", "Byte count", "Block/packet count" };
static const char *ch_dscp[]    = { "default", "cs0", "cs1", "cs2", "cs3", "cs4", "cs5", "cs6", "cs7",
                                    "af11", "af12", "af13", "af21", "af22", "af23", "af31", "af32", "af33",
                                    "af41", "af42", "af43", "ef", "va", "raw TOS byte" };
static const char *ch_payload[] = { "Random", "ASCII 0-9 (iperf2)", "Zeros 0x00", "Ones 0xFF",
                                    "Alternating 55/AA", "Custom hex", "Custom text", "File contents" };
static const char *ch_bool[]    = { "off", "on" };

#define NCH(a) ((int)(sizeof(a) / sizeof((a)[0])))

typedef struct field {
    const char  *key;       /* profile key; NULL for sections */
    const char  *label;
    ftype_t      type;
    const char **choices;
    int          nchoices;
    long         min, max;  /* FT_INT range */
    const char  *help;
    char         sval[VAL_LEN];
    int          ival;
} field_t;

enum {
    S_TARGET, F_HOST, F_PORT, F_IPVER, F_BIND, F_CPORT, F_CONNTO,
    S_TRAFFIC, F_PROTO, F_DIR, F_STREAMS, F_LIMIT, F_DURATION, F_AMOUNT, F_RATE, F_LEN, F_INTERVAL, F_OMIT,
    S_QOS, F_DSCP, F_TOS, F_DF,
    S_PAYLOAD, F_PAYLOAD, F_PAYVAL,
    S_TUNING, F_WINDOW, F_MSS, F_NODELAY, F_CONG, F_ZEROCOPY, F_UDP64, F_EXTRA,
    NFIELDS
};

static field_t fields[NFIELDS] = {
    [S_TARGET]   = { NULL, "Target", FT_SECTION },
    [F_HOST]     = { "host", "Server host", FT_TEXT, NULL, 0, 0, 0,
                     "Host name or address of the iperf3 server (iperf3 -s) to send traffic to" },
    [F_PORT]     = { "port", "Server port", FT_INT, NULL, 0, 1, 65535, "Control/data port of the server (-p)" },
    [F_IPVER]    = { "ipver", "IP version", FT_CHOICE, ch_ipver, NCH(ch_ipver), 0, 0, "Restrict to IPv4 (-4) or IPv6 (-6)" },
    [F_BIND]     = { "bind", "Bind address", FT_TEXT, NULL, 0, 0, 0,
                     "Local address to source traffic from (-B), optionally addr%dev. Empty = any" },
    [F_CPORT]    = { "cport", "Client port", FT_INT, NULL, 0, 0, 65535, "Fixed local source port (--cport). 0 = ephemeral" },
    [F_CONNTO]   = { "connect_timeout", "Connect timeout ms", FT_INT, NULL, 0, 0, 600000,
                     "Control connection setup timeout in ms (--connect-timeout). 0 = OS default" },

    [S_TRAFFIC]  = { NULL, "Traffic profile", FT_SECTION },
    [F_PROTO]    = { "protocol", "Protocol", FT_CHOICE, ch_proto, NCH(ch_proto), 0, 0,
                     "Transport protocol for the data streams (default TCP, -u UDP, --sctp)" },
    [F_DIR]      = { "direction", "Direction", FT_CHOICE, ch_dir, NCH(ch_dir), 0, 0,
                     "Who generates the traffic: this host, the server (-R), or both (--bidir)" },
    [F_STREAMS]  = { "streams", "Parallel streams", FT_INT, NULL, 0, 1, MAX_STREAMS, "Number of parallel flows (-P)" },
    [F_LIMIT]    = { "limit", "Stop after", FT_CHOICE, ch_limit, NCH(ch_limit), 0, 0,
                     "End the test after a time (-t), a byte count (-n) or a block/packet count (-k)" },
    [F_DURATION] = { "duration", "Duration (s)", FT_INT, NULL, 0, 0, 86400, "Test length in seconds (-t). 0 = run until stopped" },
    [F_AMOUNT]   = { "amount", "Amount", FT_TEXT, NULL, 0, 0, 0,
                     "Bytes (-n) or blocks (-k) to send, K/M/G suffixes allowed, e.g. 500M" },
    [F_RATE]     = { "rate", "Target bitrate", FT_TEXT, NULL, 0, 0, 0,
                     "Per-stream rate (-b): e.g. 100M, 1.5G, 0 = unlimited, rate/burst e.g. 10M/100. Empty = iperf3 default" },
    [F_LEN]      = { "length", "Packet/block size", FT_TEXT, NULL, 0, 0, 0,
                     "Bytes per write/datagram (-l), K/M suffixes allowed. Empty = default (128K TCP, path MTU UDP)" },
    [F_INTERVAL] = { "interval", "Stats interval (s)", FT_TEXT, NULL, 0, 0, 0, "Seconds between live samples (-i), e.g. 1 or 0.5" },
    [F_OMIT]     = { "omit", "Omit warm-up (s)", FT_INT, NULL, 0, 0, 600, "Ignore the first N seconds, e.g. TCP slow start (-O)" },

    [S_QOS]      = { NULL, "QoS / IP header", FT_SECTION },
    [F_DSCP]     = { "dscp", "DSCP class", FT_CHOICE, ch_dscp, NCH(ch_dscp), 0, 0,
                     "DiffServ code point to mark packets with (--dscp), or a raw TOS byte (-S)" },
    [F_TOS]      = { "tos", "Raw TOS byte", FT_TEXT, NULL, 0, 0, 0, "TOS byte when DSCP class is 'raw TOS byte' (-S), e.g. 0xb8 or 184" },
    [F_DF]       = { "dont_fragment", "Don't fragment", FT_BOOL, ch_bool, 2, 0, 0, "Set the IPv4 DF bit (--dont-fragment, UDP)" },

    [S_PAYLOAD]  = { NULL, "Payload", FT_SECTION },
    [F_PAYLOAD]  = { "payload", "Data pattern", FT_CHOICE, ch_payload, NCH(ch_payload), 0, 0,
                     "What bytes go into each packet. Low-entropy patterns expose compression in the path" },
    [F_PAYVAL]   = { "payload_value", "Pattern / file", FT_TEXT, NULL, 0, 0, 0,
                     "Hex bytes (e.g. de:ad:be:ef), text, or a file path depending on the data pattern" },

    [S_TUNING]   = { NULL, "Transport tuning", FT_SECTION },
    [F_WINDOW]   = { "window", "Socket buffer", FT_TEXT, NULL, 0, 0, 0, "Socket buffer / TCP window size (-w), e.g. 4M. Empty = OS default" },
    [F_MSS]      = { "mss", "TCP MSS", FT_INT, NULL, 0, 0, 65535, "Maximum segment size (-M). 0 = OS default" },
    [F_NODELAY]  = { "nodelay", "No delay (Nagle off)", FT_BOOL, ch_bool, 2, 0, 0, "Disable Nagle's algorithm (-N)" },
    [F_CONG]     = { "congestion", "Congestion control", FT_TEXT, NULL, 0, 0, 0, "TCP congestion algorithm (-C), e.g. cubic, bbr. Empty = default" },
    [F_ZEROCOPY] = { "zerocopy", "Zero-copy send", FT_BOOL, ch_bool, 2, 0, 0, "Use sendfile()/MSG_ZEROCOPY for sending (-Z)" },
    [F_UDP64]    = { "udp64", "64-bit UDP counters", FT_BOOL, ch_bool, 2, 0, 0, "Use 64-bit sequence numbers in UDP packets (--udp-counters-64bit)" },
    [F_EXTRA]    = { "extra_args", "Extra iperf3 args", FT_TEXT, NULL, 0, 0, 0,
                     "Additional raw iperf3 options appended to the command line (space separated)" },
};

static void
set_defaults(void)
{
    int i;
    for (i = 0; i < NFIELDS; i++) {
        fields[i].sval[0] = '\0';
        fields[i].ival = 0;
    }
    snprintf(fields[F_HOST].sval, VAL_LEN, "127.0.0.1");
    fields[F_PORT].ival = 5201;
    fields[F_STREAMS].ival = 1;
    fields[F_DURATION].ival = 10;
    snprintf(fields[F_AMOUNT].sval, VAL_LEN, "100M");
    snprintf(fields[F_INTERVAL].sval, VAL_LEN, "1");
}

static int
field_proto(void) { return fields[F_PROTO].ival; }

/* Is a field meaningful with the current settings? Irrelevant fields are dimmed and skipped. */
static int
field_enabled(int i)
{
    int proto = field_proto();
    switch (i) {
    case F_DURATION: return fields[F_LIMIT].ival == LIM_TIME;
    case F_AMOUNT:   return fields[F_LIMIT].ival != LIM_TIME;
    case F_TOS:      return fields[F_DSCP].ival == NCH(ch_dscp) - 1;
    case F_DF:       return proto == PROTO_UDP;
    case F_PAYVAL: {
        int p = fields[F_PAYLOAD].ival;
        return p == PL_HEX || p == PL_TEXT || p == PL_FILE;
    }
    case F_MSS:      return proto == PROTO_TCP || proto == PROTO_SCTP;
    case F_NODELAY:  return proto == PROTO_TCP || proto == PROTO_SCTP;
    case F_CONG:     return proto == PROTO_TCP;
    case F_UDP64:    return proto == PROTO_UDP;
    default:         return fields[i].type != FT_SECTION;
    }
}

static void
field_value_str(int i, char *out, size_t len)
{
    field_t *f = &fields[i];
    switch (f->type) {
    case FT_TEXT:
        if (f->sval[0])
            snprintf(out, len, "%s", f->sval);
        else if (i == F_RATE)
            snprintf(out, len, "%s", field_proto() == PROTO_UDP ? "(default 1M)" : "(unlimited)");
        else
            snprintf(out, len, "(default)");
        break;
    case FT_INT:
        if (f->ival == 0 && (i == F_CPORT || i == F_MSS || i == F_CONNTO))
            snprintf(out, len, "(auto)");
        else if (f->ival == 0 && i == F_DURATION)
            snprintf(out, len, "0 (until stopped)");
        else
            snprintf(out, len, "%d", f->ival);
        break;
    case FT_CHOICE:
    case FT_BOOL:
        snprintf(out, len, "%s", f->choices[f->ival]);
        break;
    default:
        out[0] = '\0';
    }
}

/* ------------------------------------------------------------------------ */
/* Validation helpers                                                        */
/* ------------------------------------------------------------------------ */

/* number with optional fraction and optional K/M/G/T suffix */
static int
valid_unit_number(const char *s, const char **end)
{
    const char *p = s;
    int digits = 0;
    while (isdigit((unsigned char)*p)) { p++; digits++; }
    if (*p == '.') {
        p++;
        while (isdigit((unsigned char)*p)) { p++; digits++; }
    }
    if (!digits)
        return 0;
    if (*p && strchr("kKmMgGtT", *p))
        p++;
    *end = p;
    return 1;
}

static int
valid_size(const char *s)
{
    const char *e;
    if (!*s) return 1;
    return valid_unit_number(s, &e) && *e == '\0';
}

static int
valid_rate(const char *s)
{
    const char *e;
    if (!*s) return 1;
    if (!valid_unit_number(s, &e))
        return 0;
    if (*e == '/') {
        e++;
        if (!isdigit((unsigned char)*e)) return 0;
        while (isdigit((unsigned char)*e)) e++;
    }
    return *e == '\0';
}

static int
valid_hex_pattern(const char *s)
{
    int nib = 0, total = 0;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2;
    for (; *s; s++) {
        if (*s == ' ' || *s == ':' || *s == '-') {
            if (nib & 1) return 0;
            continue;
        }
        if (!isxdigit((unsigned char)*s)) return 0;
        nib++;
        total++;
    }
    return total > 0 && (nib % 2) == 0 && total / 2 <= 1024;
}

static int
valid_tos(const char *s)
{
    char *e;
    long v;
    if (!*s) return 0;
    errno = 0;
    v = strtol(s, &e, 0);
    return errno == 0 && *e == '\0' && v >= 0 && v <= 255;
}

/* Returns NULL when the configuration can run, otherwise a message. */
static const char *
validate_config(void)
{
    static char msg[256];
    int proto = field_proto();
    int pl = fields[F_PAYLOAD].ival;

    if (!fields[F_HOST].sval[0])
        return "Server host is empty";
    if (!valid_rate(fields[F_RATE].sval))
        return "Target bitrate must look like 100M, 1.5G or 10M/100";
    if (!valid_size(fields[F_LEN].sval))
        return "Packet/block size must look like 1460, 64K or 1M";
    if (!valid_size(fields[F_WINDOW].sval))
        return "Socket buffer must look like 256K or 4M";
    if (fields[F_LIMIT].ival != LIM_TIME && (!fields[F_AMOUNT].sval[0] || !valid_size(fields[F_AMOUNT].sval)))
        return "Amount must look like 500M or 10000";
    if (fields[F_INTERVAL].sval[0]) {
        char *e;
        double d = strtod(fields[F_INTERVAL].sval, &e);
        if (*e || d < 0.1 || d > 60)
            return "Stats interval must be between 0.1 and 60 seconds";
    }
    if (field_enabled(F_TOS) && !valid_tos(fields[F_TOS].sval))
        return "Raw TOS byte must be 0-255 (decimal, 0x.. hex or 0.. octal)";
    if (pl == PL_HEX && !valid_hex_pattern(fields[F_PAYVAL].sval))
        return "Custom hex must be pairs of hex digits (max 1024 bytes), e.g. de:ad:be:ef";
    if (pl == PL_TEXT && (!fields[F_PAYVAL].sval[0] || strlen(fields[F_PAYVAL].sval) > 1024))
        return "Custom text pattern must be 1-1024 characters";
    if (pl == PL_FILE) {
        struct stat st;
        if (proto == PROTO_UDP)
            return "iperf3 cannot send a file over UDP; use TCP or SCTP, or a pattern";
        if (fields[F_DIR].ival != DIR_UP)
            return "File payload only works in upload direction (in download the file is the destination)";
        if (stat(fields[F_PAYVAL].sval, &st) != 0 || !S_ISREG(st.st_mode)) {
            snprintf(msg, sizeof(msg), "Payload file not found: %.200s", fields[F_PAYVAL].sval);
            return msg;
        }
    }
    return NULL;
}

/* ------------------------------------------------------------------------ */
/* Command line construction                                                 */
/* ------------------------------------------------------------------------ */

typedef struct argv_buf {
    char *v[MAX_ARGS + 1];
    int   n;
} argv_buf_t;

static void
av_add(argv_buf_t *a, const char *s)
{
    if (a->n < MAX_ARGS) {
        a->v[a->n++] = strdup(s);
        a->v[a->n] = NULL;
    }
}

static void
av_add2(argv_buf_t *a, const char *opt, const char *val)
{
    av_add(a, opt);
    av_add(a, val);
}

static void
av_free(argv_buf_t *a)
{
    int i;
    for (i = 0; i < a->n; i++)
        free(a->v[i]);
    a->n = 0;
    a->v[0] = NULL;
}

static char iperf3_path[PATH_MAX] = "iperf3";

static void
build_args(argv_buf_t *a)
{
    char tmp[VAL_LEN + 16];
    int proto = field_proto();

    a->n = 0;
    av_add(a, iperf3_path);
    av_add2(a, "-c", fields[F_HOST].sval);
    snprintf(tmp, sizeof(tmp), "%d", fields[F_PORT].ival);
    av_add2(a, "-p", tmp);
    if (fields[F_IPVER].ival == 1) av_add(a, "-4");
    if (fields[F_IPVER].ival == 2) av_add(a, "-6");
    if (fields[F_BIND].sval[0]) av_add2(a, "-B", fields[F_BIND].sval);
    if (fields[F_CPORT].ival) {
        snprintf(tmp, sizeof(tmp), "%d", fields[F_CPORT].ival);
        av_add2(a, "--cport", tmp);
    }
    if (fields[F_CONNTO].ival) {
        snprintf(tmp, sizeof(tmp), "%d", fields[F_CONNTO].ival);
        av_add2(a, "--connect-timeout", tmp);
    }

    if (proto == PROTO_UDP) av_add(a, "-u");
    if (proto == PROTO_SCTP) av_add(a, "--sctp");
    if (fields[F_DIR].ival == DIR_DOWN) av_add(a, "-R");
    if (fields[F_DIR].ival == DIR_BIDIR) av_add(a, "--bidir");
    if (fields[F_STREAMS].ival > 1) {
        snprintf(tmp, sizeof(tmp), "%d", fields[F_STREAMS].ival);
        av_add2(a, "-P", tmp);
    }
    switch (fields[F_LIMIT].ival) {
    case LIM_TIME:
        snprintf(tmp, sizeof(tmp), "%d", fields[F_DURATION].ival);
        av_add2(a, "-t", tmp);
        break;
    case LIM_BYTES:  av_add2(a, "-n", fields[F_AMOUNT].sval); break;
    case LIM_BLOCKS: av_add2(a, "-k", fields[F_AMOUNT].sval); break;
    }
    if (fields[F_RATE].sval[0]) av_add2(a, "-b", fields[F_RATE].sval);
    if (fields[F_LEN].sval[0]) av_add2(a, "-l", fields[F_LEN].sval);
    if (fields[F_INTERVAL].sval[0]) av_add2(a, "-i", fields[F_INTERVAL].sval);
    if (fields[F_OMIT].ival) {
        snprintf(tmp, sizeof(tmp), "%d", fields[F_OMIT].ival);
        av_add2(a, "-O", tmp);
    }

    if (fields[F_DSCP].ival == NCH(ch_dscp) - 1)
        av_add2(a, "-S", fields[F_TOS].sval);
    else if (fields[F_DSCP].ival > 0)
        av_add2(a, "--dscp", ch_dscp[fields[F_DSCP].ival]);
    if (field_enabled(F_DF) && fields[F_DF].ival) av_add(a, "--dont-fragment");

    switch (fields[F_PAYLOAD].ival) {
    case PL_ASCII: av_add(a, "--repeating-payload"); break;
    case PL_ZEROS: av_add2(a, "--payload-pattern", "hex:00"); break;
    case PL_ONES:  av_add2(a, "--payload-pattern", "hex:ff"); break;
    case PL_ALT:   av_add2(a, "--payload-pattern", "hex:55aa"); break;
    case PL_HEX:
        snprintf(tmp, sizeof(tmp), "hex:%s", fields[F_PAYVAL].sval);
        av_add2(a, "--payload-pattern", tmp);
        break;
    case PL_TEXT:
        snprintf(tmp, sizeof(tmp), "text:%s", fields[F_PAYVAL].sval);
        av_add2(a, "--payload-pattern", tmp);
        break;
    case PL_FILE:  av_add2(a, "-F", fields[F_PAYVAL].sval); break;
    }

    if (fields[F_WINDOW].sval[0]) av_add2(a, "-w", fields[F_WINDOW].sval);
    if (field_enabled(F_MSS) && fields[F_MSS].ival) {
        snprintf(tmp, sizeof(tmp), "%d", fields[F_MSS].ival);
        av_add2(a, "-M", tmp);
    }
    if (field_enabled(F_NODELAY) && fields[F_NODELAY].ival) av_add(a, "-N");
    if (field_enabled(F_CONG) && fields[F_CONG].sval[0]) av_add2(a, "-C", fields[F_CONG].sval);
    if (fields[F_ZEROCOPY].ival) av_add(a, "-Z");
    if (field_enabled(F_UDP64) && fields[F_UDP64].ival) av_add(a, "--udp-counters-64bit");

    if (fields[F_EXTRA].sval[0]) {
        char buf[VAL_LEN], *save = NULL, *tok;
        snprintf(buf, sizeof(buf), "%s", fields[F_EXTRA].sval);
        for (tok = strtok_r(buf, " \t", &save); tok; tok = strtok_r(NULL, " \t", &save))
            av_add(a, tok);
    }

    av_add(a, "--json-stream");
    av_add(a, "--forceflush");
}

/* Shell-quoted, human readable version of the command line. */
static void
format_command(char *out, size_t len)
{
    argv_buf_t a = { { NULL }, 0 };
    size_t o = 0;
    int i;

    build_args(&a);
    out[0] = '\0';
    for (i = 0; i < a.n && o + 1 < len; i++) {
        const char *s = a.v[i];
        int needq = (*s == '\0') || strpbrk(s, " \t\"'\\$`!*?&;|<>(){}[]#~") != NULL;
        const char *disp = s;
        if (i == 0) {
            /* show the program name only; the full engine path is in the log */
            const char *slash = strrchr(s, '/');
            disp = slash ? slash + 1 : s;
            if (strncmp(disp, "lt-", 3) == 0) disp += 3;
            needq = 0;
        }
        if (needq) {
            const char *p;
            o += snprintf(out + o, len - o, "%s'", i ? " " : "");
            for (p = disp; *p && o + 5 < len; p++) {
                if (*p == '\'')
                    o += snprintf(out + o, len - o, "'\\''");
                else
                    out[o++] = *p;
            }
            if (o + 1 < len) { out[o++] = '\''; out[o] = '\0'; }
        } else {
            o += snprintf(out + o, len - o, "%s%s", i ? " " : "", disp);
        }
        if (o >= len) { o = len - 1; break; }
    }
    av_free(&a);
}

/* ------------------------------------------------------------------------ */
/* Presets and profiles                                                      */
/* ------------------------------------------------------------------------ */

typedef struct preset {
    const char *name;
    const char *settings;   /* "key=value;key=value" applied on top of defaults (host/port kept) */
} preset_t;

static const preset_t presets[] = {
    { "TCP bulk throughput (4 flows)",  "protocol=TCP;streams=4;duration=10" },
    { "TCP download (reverse, 4 flows)", "protocol=TCP;direction=Download (S->C);streams=4;duration=10" },
    { "TCP bidirectional",              "protocol=TCP;direction=Bidirectional;streams=2;duration=10" },
    { "UDP line-rate blast 1G",         "protocol=UDP;rate=1G;length=1460;dont_fragment=on;duration=10" },
    { "UDP 64-byte PPS stress",         "protocol=UDP;rate=200M;length=64;udp64=on;duration=10" },
    { "UDP jumbo frames (9000 MTU)",    "protocol=UDP;rate=5G;length=8972;duration=10" },
    { "VoIP G.711 call (EF)",           "protocol=UDP;rate=68.8K;length=172;dscp=ef;duration=30" },
    { "Video stream 8 Mbps (AF41)",     "protocol=UDP;rate=8M;length=1200;dscp=af41;duration=30" },
    { "Compression probe (all zeros)",  "protocol=TCP;payload=Zeros 0x00;duration=10" },
    { "Marker pattern DEADBEEF",        "protocol=UDP;rate=100M;payload=Custom hex;payload_value=de:ad:be:ef;duration=10" },
    { "SCTP multi-stream",              "protocol=SCTP;streams=4;duration=10" },
};
#define NPRESETS ((int)(sizeof(presets) / sizeof(presets[0])))

/* Set one field from a textual value. Returns 0 on success. */
static int
set_field_from_str(const char *key, const char *val)
{
    int i, c;
    for (i = 0; i < NFIELDS; i++) {
        field_t *f = &fields[i];
        if (!f->key || strcmp(f->key, key) != 0)
            continue;
        switch (f->type) {
        case FT_TEXT:
            snprintf(f->sval, VAL_LEN, "%s", val);
            return 0;
        case FT_INT: {
            char *e;
            long v = strtol(val, &e, 10);
            if (*e || v < f->min || v > f->max) return -1;
            f->ival = (int)v;
            return 0;
        }
        case FT_CHOICE:
        case FT_BOOL:
            for (c = 0; c < f->nchoices; c++)
                if (strcasecmp(f->choices[c], val) == 0) {
                    f->ival = c;
                    return 0;
                }
            return -1;
        default:
            return -1;
        }
    }
    return -1;
}

static void
apply_settings_string(const char *s)
{
    char buf[1024], *save = NULL, *tok;
    snprintf(buf, sizeof(buf), "%s", s);
    for (tok = strtok_r(buf, ";", &save); tok; tok = strtok_r(NULL, ";", &save)) {
        char *eq = strchr(tok, '=');
        if (!eq) continue;
        *eq = '\0';
        set_field_from_str(tok, eq + 1);
    }
}

static void
apply_preset(int idx)
{
    char host[VAL_LEN], bind[VAL_LEN];
    int port = fields[F_PORT].ival, ipver = fields[F_IPVER].ival;
    snprintf(host, sizeof(host), "%s", fields[F_HOST].sval);
    snprintf(bind, sizeof(bind), "%s", fields[F_BIND].sval);
    set_defaults();
    snprintf(fields[F_HOST].sval, VAL_LEN, "%s", host);
    snprintf(fields[F_BIND].sval, VAL_LEN, "%s", bind);
    fields[F_PORT].ival = port;
    fields[F_IPVER].ival = ipver;
    apply_settings_string(presets[idx].settings);
}

static int
profile_dir(char *out, size_t len)
{
    const char *xdg = getenv("XDG_CONFIG_HOME");
    const char *home = getenv("HOME");
    char base[PATH_MAX - 16];
    if (xdg && *xdg)
        snprintf(base, sizeof(base), "%s", xdg);
    else if (home && *home)
        snprintf(base, sizeof(base), "%s/.config", home);
    else
        return -1;
    mkdir(base, 0755);
    snprintf(out, len, "%s/iperf3-tui", base);
    mkdir(out, 0755);
    return 0;
}

static int
valid_profile_name(const char *n)
{
    if (!*n || strlen(n) > 64) return 0;
    for (; *n; n++)
        if (!isalnum((unsigned char)*n) && *n != '-' && *n != '_' && *n != '.')
            return 0;
    return 1;
}

static int
save_profile(const char *name, char *err, size_t errlen)
{
    char dir[PATH_MAX], path[PATH_MAX + 80], val[VAL_LEN];
    FILE *fp;
    int i;

    if (!valid_profile_name(name)) {
        snprintf(err, errlen, "Profile names may use letters, digits, '-', '_' and '.'");
        return -1;
    }
    if (profile_dir(dir, sizeof(dir)) < 0) {
        snprintf(err, errlen, "Cannot determine config directory (HOME unset)");
        return -1;
    }
    snprintf(path, sizeof(path), "%s/%s.profile", dir, name);
    fp = fopen(path, "w");
    if (!fp) {
        snprintf(err, errlen, "Cannot write %s: %s", path, strerror(errno));
        return -1;
    }
    fprintf(fp, "# iperf3-tui profile\n");
    for (i = 0; i < NFIELDS; i++) {
        field_t *f = &fields[i];
        if (!f->key) continue;
        switch (f->type) {
        case FT_TEXT:   snprintf(val, sizeof(val), "%s", f->sval); break;
        case FT_INT:    snprintf(val, sizeof(val), "%d", f->ival); break;
        default:        snprintf(val, sizeof(val), "%s", f->choices[f->ival]); break;
        }
        fprintf(fp, "%s=%s\n", f->key, val);
    }
    if (fclose(fp) != 0) {
        snprintf(err, errlen, "Error writing %s", path);
        return -1;
    }
    snprintf(err, errlen, "%s", path);
    return 0;
}

static int
load_profile(const char *name, char *err, size_t errlen)
{
    char dir[PATH_MAX], path[PATH_MAX + 80], line[VAL_LEN + 64];
    FILE *fp;
    int bad = 0;

    if (!valid_profile_name(name)) {
        snprintf(err, errlen, "Invalid profile name");
        return -1;
    }
    if (profile_dir(dir, sizeof(dir)) < 0) {
        snprintf(err, errlen, "Cannot determine config directory (HOME unset)");
        return -1;
    }
    snprintf(path, sizeof(path), "%s/%s.profile", dir, name);
    fp = fopen(path, "r");
    if (!fp) {
        snprintf(err, errlen, "Cannot open %s: %s", path, strerror(errno));
        return -1;
    }
    set_defaults();
    while (fgets(line, sizeof(line), fp)) {
        char *eq;
        line[strcspn(line, "\r\n")] = '\0';
        if (line[0] == '#' || !(eq = strchr(line, '=')))
            continue;
        *eq = '\0';
        if (set_field_from_str(line, eq + 1) < 0)
            bad++;
    }
    fclose(fp);
    if (bad)
        snprintf(err, errlen, "Loaded %s (%d unrecognised entries ignored)", path, bad);
    else
        snprintf(err, errlen, "Loaded %s", path);
    return 0;
}

static void
list_profiles(char *out, size_t len)
{
    char dir[PATH_MAX];
    DIR *d;
    struct dirent *de;
    size_t o = 0;

    out[0] = '\0';
    if (profile_dir(dir, sizeof(dir)) < 0 || (d = opendir(dir)) == NULL)
        return;
    while ((de = readdir(d)) != NULL) {
        size_t n = strlen(de->d_name);
        if (n > 8 && strcmp(de->d_name + n - 8, ".profile") == 0 && o + n + 2 < len)
            o += snprintf(out + o, len - o, "%s%.*s", o ? ", " : "", (int)(n - 8), de->d_name);
    }
    closedir(d);
}

/* ------------------------------------------------------------------------ */
/* Event log                                                                 */
/* ------------------------------------------------------------------------ */

typedef struct log_line {
    char text[200];
    int  color;
} log_line_t;

static log_line_t log_lines[LOG_LEN];
static int log_head, log_count;

static void
tlog(int color, const char *fmt, ...)
{
    va_list ap;
    char ts[16];
    time_t now = time(NULL);
    struct tm tm;
    log_line_t *l = &log_lines[log_head];

    localtime_r(&now, &tm);
    strftime(ts, sizeof(ts), "%H:%M:%S", &tm);
    int o = snprintf(l->text, sizeof(l->text), "%s ", ts);
    va_start(ap, fmt);
    vsnprintf(l->text + o, sizeof(l->text) - o, fmt, ap);
    va_end(ap);
    l->color = color;
    log_head = (log_head + 1) % LOG_LEN;
    if (log_count < LOG_LEN) log_count++;
}

/* ------------------------------------------------------------------------ */
/* Test runner and statistics                                                */
/* ------------------------------------------------------------------------ */

typedef enum { ST_IDLE, ST_CONNECTING, ST_RUNNING, ST_STOPPING, ST_DONE, ST_ERROR } run_state_t;

static const char *state_names[] = { "IDLE", "CONNECTING", "RUNNING", "STOPPING", "DONE", "ERROR" };

typedef struct stream_stat {
    int    socket;
    int    sender;
    double bps;
    double bytes;
    long   retrans;
    double rtt_ms;
    double cwnd;
    double jitter_ms;
    double lost_pct;
    long   packets;
} stream_stat_t;

typedef struct run {
    run_state_t state;
    pid_t       pid;
    int         fd_out, fd_err;
    char       *buf_out;  size_t len_out, cap_out;
    char       *buf_err;  size_t len_err, cap_err;
    struct timeval t_start, t_stop_req;
    double      planned;          /* planned duration in seconds, 0 if unknown */
    int         protocol_udp;
    int         bidir;
    int         reverse;

    double      tx_hist[HIST_LEN], rx_hist[HIST_LEN];
    int         hist_n;           /* number of samples recorded */
    double      tx_now, rx_now, tx_peak, rx_peak;
    double      tx_bytes, rx_bytes;
    long        tx_packets, rx_packets;
    long        retrans;
    double      jitter_ms, lost_pct;
    int         have_rx_udp;
    double      elapsed;          /* from interval end timestamps */

    stream_stat_t streams[MAX_STREAMS];
    int         nstreams;

    /* final results */
    int         have_end;
    double      end_tx_bps, end_rx_bps, end_tx_bytes, end_rx_bytes;
    double      end_lost_pct, end_jitter;
    long        end_retrans, end_lost, end_packets;
    double      cpu_local, cpu_remote;
    char        error[256];
    int         exit_code;
    int         user_stopped;     /* stop requested from the UI */
} run_t;

static run_t R;

static double
tv_diff(struct timeval *a, struct timeval *b)
{
    return (a->tv_sec - b->tv_sec) + (a->tv_usec - b->tv_usec) / 1e6;
}

static void
fmt_rate(double bps, char *out, size_t len)
{
    const char *u[] = { "bit/s", "Kbit/s", "Mbit/s", "Gbit/s", "Tbit/s" };
    int i = 0;
    while (bps >= 1000.0 && i < 4) { bps /= 1000.0; i++; }
    snprintf(out, len, "%7.2f %s", bps, u[i]);
}

static void
fmt_rate_short(double bps, char *out, size_t len)
{
    const char *u[] = { "", "K", "M", "G", "T" };
    int i = 0;
    while (bps >= 1000.0 && i < 4) { bps /= 1000.0; i++; }
    snprintf(out, len, "%6.1f%sb/s", bps, u[i]);
}

static void
fmt_bytes(double b, char *out, size_t len)
{
    const char *u[] = { "B", "KiB", "MiB", "GiB", "TiB" };
    int i = 0;
    while (b >= 1024.0 && i < 4) { b /= 1024.0; i++; }
    snprintf(out, len, "%.2f %s", b, u[i]);
}

static double
jnum(cJSON *o, const char *k, double dflt)
{
    cJSON *v = o ? cJSON_GetObjectItem(o, k) : NULL;
    return (v && cJSON_IsNumber(v)) ? v->valuedouble : dflt;
}

static int
jtrue(cJSON *o, const char *k)
{
    cJSON *v = o ? cJSON_GetObjectItem(o, k) : NULL;
    return v && cJSON_IsTrue(v);
}

static stream_stat_t *
stream_slot(int sock)
{
    int i;
    for (i = 0; i < R.nstreams; i++)
        if (R.streams[i].socket == sock)
            return &R.streams[i];
    if (R.nstreams >= MAX_STREAMS)
        return NULL;
    memset(&R.streams[R.nstreams], 0, sizeof(stream_stat_t));
    R.streams[R.nstreams].socket = sock;
    return &R.streams[R.nstreams++];
}

static void
account_sum(cJSON *sum, double *tx_iv, double *rx_iv)
{
    double bps, bytes;
    if (!sum) return;
    bps = jnum(sum, "bits_per_second", 0);
    bytes = jnum(sum, "bytes", 0);
    if (jtrue(sum, "omitted"))
        return;
    if (jtrue(sum, "sender")) {
        *tx_iv += bps;
        R.tx_bytes += bytes;
        R.tx_packets += (long)jnum(sum, "packets", 0);
        R.retrans += (long)jnum(sum, "retransmits", 0);
    } else {
        *rx_iv += bps;
        R.rx_bytes += bytes;
        R.rx_packets += (long)jnum(sum, "packets", 0);
        if (cJSON_GetObjectItem(sum, "jitter_ms")) {
            R.jitter_ms = jnum(sum, "jitter_ms", 0);
            R.lost_pct = jnum(sum, "lost_percent", 0);
            R.have_rx_udp = 1;
        }
    }
    R.elapsed = jnum(sum, "end", R.elapsed);
}

static void
handle_interval(cJSON *data)
{
    cJSON *streams = cJSON_GetObjectItem(data, "streams");
    cJSON *s;
    double tx = 0, rx = 0;
    int omitted = 0;

    if (R.state == ST_CONNECTING)
        R.state = ST_RUNNING;

    cJSON_ArrayForEach(s, streams) {
        stream_stat_t *st = stream_slot((int)jnum(s, "socket", -1));
        if (!st) continue;
        st->sender = jtrue(s, "sender");
        st->bps = jnum(s, "bits_per_second", 0);
        st->bytes += jnum(s, "bytes", 0);
        st->retrans += (long)jnum(s, "retransmits", 0);
        st->rtt_ms = jnum(s, "rtt", 0) / 1000.0;
        st->cwnd = jnum(s, "snd_cwnd", 0);
        st->jitter_ms = jnum(s, "jitter_ms", st->jitter_ms);
        st->lost_pct = jnum(s, "lost_percent", st->lost_pct);
        st->packets += (long)jnum(s, "packets", 0);
        omitted |= jtrue(s, "omitted");
    }

    account_sum(cJSON_GetObjectItem(data, "sum"), &tx, &rx);
    account_sum(cJSON_GetObjectItem(data, "sum_bidir_reverse"), &tx, &rx);

    if (omitted) {
        tlog(C_DIM, "warm-up interval omitted from statistics");
        return;
    }
    R.tx_now = tx;
    R.rx_now = rx;
    if (tx > R.tx_peak) R.tx_peak = tx;
    if (rx > R.rx_peak) R.rx_peak = rx;
    R.tx_hist[R.hist_n % HIST_LEN] = tx;
    R.rx_hist[R.hist_n % HIST_LEN] = rx;
    R.hist_n++;
}

static void
handle_start(cJSON *data)
{
    cJSON *c, *conn = cJSON_GetObjectItem(data, "connected");
    cJSON *ts = cJSON_GetObjectItem(data, "test_start");
    cJSON *ver = cJSON_GetObjectItem(data, "version");
    cJSON *cs = cJSON_GetObjectItem(data, "connecting_to");
    int n = 0;

    if (ver && cJSON_IsString(ver))
        tlog(C_DIM, "%s", ver->valuestring);
    if (cs) {
        cJSON *h = cJSON_GetObjectItem(cs, "host");
        tlog(C_LABEL, "connecting to %s port %d", h && cJSON_IsString(h) ? h->valuestring : "?",
             (int)jnum(cs, "port", 0));
    }
    cJSON_ArrayForEach(c, conn) {
        cJSON *lh = cJSON_GetObjectItem(c, "local_host"), *rh = cJSON_GetObjectItem(c, "remote_host");
        if (n < 8)
            tlog(C_OK, "flow %d: %s:%d -> %s:%d", (int)jnum(c, "socket", 0),
                 lh && cJSON_IsString(lh) ? lh->valuestring : "?", (int)jnum(c, "local_port", 0),
                 rh && cJSON_IsString(rh) ? rh->valuestring : "?", (int)jnum(c, "remote_port", 0));
        n++;
    }
    if (n > 8)
        tlog(C_OK, "... %d flows connected", n);
    if (ts) {
        cJSON *p = cJSON_GetObjectItem(ts, "protocol");
        tlog(C_LABEL, "%s, %d stream(s), block %d bytes, %s %d", p && cJSON_IsString(p) ? p->valuestring : "?",
             (int)jnum(ts, "num_streams", 0), (int)jnum(ts, "blksize", 0),
             jnum(ts, "bytes", 0) > 0 ? "bytes" : (jnum(ts, "blocks", 0) > 0 ? "blocks" : "seconds"),
             (int)(jnum(ts, "bytes", 0) > 0 ? jnum(ts, "bytes", 0) :
                   (jnum(ts, "blocks", 0) > 0 ? jnum(ts, "blocks", 0) : jnum(ts, "duration", 0))));
        if (jnum(ts, "duration", 0) > 0 && jnum(ts, "bytes", 0) == 0 && jnum(ts, "blocks", 0) == 0)
            R.planned = jnum(ts, "duration", 0) + jnum(ts, "omit", 0);
    }
    R.state = ST_RUNNING;
}

static void
end_sum(cJSON *data, const char *sent_key, const char *recv_key)
{
    cJSON *s = cJSON_GetObjectItem(data, sent_key);
    cJSON *r = cJSON_GetObjectItem(data, recv_key);
    /* sum_sent is always measured on the sending side; which side that is
     * depends on direction, so attribute by the 'sender' flag of the local view. */
    if (s) {
        R.end_retrans += (long)jnum(s, "retransmits", 0);
    }
    if (r) {
        if (cJSON_GetObjectItem(r, "lost_percent")) {
            R.end_lost_pct = jnum(r, "lost_percent", 0);
            R.end_lost += (long)jnum(r, "lost_packets", 0);
            R.end_packets += (long)jnum(r, "packets", 0);
            R.end_jitter = jnum(r, "jitter_ms", 0);
        }
    }
}

static void
handle_end(cJSON *data)
{
    cJSON *cpu = cJSON_GetObjectItem(data, "cpu_utilization_percent");
    cJSON *ss = cJSON_GetObjectItem(data, "sum_sent");
    cJSON *sr = cJSON_GetObjectItem(data, "sum_received");
    cJSON *bs = cJSON_GetObjectItem(data, "sum_sent_bidir_reverse");
    cJSON *br = cJSON_GetObjectItem(data, "sum_received_bidir_reverse");
    char a[32], b[32], c[32];

    if (!ss && !sr) {
        /* empty end object after an error */
        return;
    }
    R.have_end = 1;
    end_sum(data, "sum_sent", "sum_received");
    if (bs || br)
        end_sum(data, "sum_sent_bidir_reverse", "sum_received_bidir_reverse");

    /*
     * Prefer the receiver's view (goodput). When a test is interrupted the
     * peer's counters are never exchanged and come back as zero, so fall back
     * to the sender's numbers in that case.
     */
    {
        double fbps = jnum(sr, "bits_per_second", 0), fbytes = jnum(sr, "bytes", 0);
        if (fbytes <= 0) { fbps = jnum(ss, "bits_per_second", 0); fbytes = jnum(ss, "bytes", 0); }
        if (R.reverse) {
            R.end_rx_bps = fbps;
            R.end_rx_bytes = fbytes;
        } else {
            R.end_tx_bps = fbps;
            R.end_tx_bytes = jnum(ss, "bytes", 0);
        }
    }
    if (bs || br) {
        double rbps = jnum(br, "bits_per_second", 0), rbytes = jnum(br, "bytes", 0);
        if (rbytes <= 0) { rbps = jnum(bs, "bits_per_second", 0); rbytes = jnum(bs, "bytes", 0); }
        R.end_rx_bps = rbps;
        R.end_rx_bytes = rbytes;
    }
    if (cpu) {
        R.cpu_local = jnum(cpu, "host_total", 0);
        R.cpu_remote = jnum(cpu, "remote_total", 0);
    }

    if (R.end_tx_bps > 0 || R.end_tx_bytes > 0) {
        fmt_rate(R.end_tx_bps, a, sizeof(a));
        fmt_bytes(R.end_tx_bytes, b, sizeof(b));
        tlog(C_TX, "summary TX: %s, %s sent", a, b);
    }
    if (R.end_rx_bps > 0 || R.end_rx_bytes > 0) {
        fmt_rate(R.end_rx_bps, a, sizeof(a));
        fmt_bytes(R.end_rx_bytes, b, sizeof(b));
        tlog(C_RX, "summary RX: %s, %s received", a, b);
    }
    if (R.protocol_udp && R.end_packets > 0) {
        snprintf(c, sizeof(c), "%.3f", R.end_jitter);
        tlog(R.end_lost ? C_WARN : C_OK, "UDP loss %ld/%ld (%.3f%%), jitter %s ms",
             R.end_lost, R.end_packets, R.end_lost_pct, c);
    } else if (!R.protocol_udp) {
        tlog(R.end_retrans ? C_WARN : C_OK, "TCP retransmits: %ld", R.end_retrans);
    }
    if (cpu)
        tlog(C_DIM, "CPU local %.1f%%, remote %.1f%%", R.cpu_local, R.cpu_remote);
}

static void
handle_json_line(const char *line)
{
    cJSON *j = cJSON_Parse(line);
    cJSON *ev, *data;

    if (!j) {
        if (*line)
            tlog(C_LABEL, "%.180s", line);
        return;
    }
    ev = cJSON_GetObjectItem(j, "event");
    data = cJSON_GetObjectItem(j, "data");
    if (ev && cJSON_IsString(ev)) {
        if (strcmp(ev->valuestring, "start") == 0)
            handle_start(data);
        else if (strcmp(ev->valuestring, "interval") == 0)
            handle_interval(data);
        else if (strcmp(ev->valuestring, "end") == 0)
            handle_end(data);
        else if (strcmp(ev->valuestring, "error") == 0) {
            if (R.user_stopped && data && cJSON_IsString(data) &&
                strncmp(data->valuestring, "interrupt", 9) == 0) {
                tlog(C_WARN, "test stopped by user");
                cJSON_Delete(j);
                return;
            }
            snprintf(R.error, sizeof(R.error), "%s",
                     data && cJSON_IsString(data) ? data->valuestring : "unknown error");
            tlog(C_ERR, "iperf3: %s", R.error);
        }
    }
    cJSON_Delete(j);
}

static void
consume(int fd, char **buf, size_t *len, size_t *cap, int is_err)
{
    char tmp[8192];
    ssize_t n;
    while ((n = read(fd, tmp, sizeof(tmp))) > 0) {
        char *nl;
        if (*len + (size_t)n + 1 > *cap) {
            size_t nc = (*cap ? *cap * 2 : 16384);
            while (nc < *len + (size_t)n + 1) nc *= 2;
            char *nb = realloc(*buf, nc);
            if (!nb) return;
            *buf = nb;
            *cap = nc;
        }
        memcpy(*buf + *len, tmp, n);
        *len += n;
        (*buf)[*len] = '\0';
        while ((nl = memchr(*buf, '\n', *len)) != NULL) {
            *nl = '\0';
            if (is_err) {
                if (**buf) tlog(C_ERR, "%.180s", *buf);
            } else {
                handle_json_line(*buf);
            }
            size_t used = (nl - *buf) + 1;
            memmove(*buf, nl + 1, *len - used);
            *len -= used;
            (*buf)[*len] = '\0';
        }
    }
}

static void
run_reset_stats(void)
{
    char *bo = R.buf_out, *be = R.buf_err;
    size_t co = R.cap_out, ce = R.cap_err;
    memset(&R, 0, sizeof(R));
    R.buf_out = bo; R.cap_out = co;
    R.buf_err = be; R.cap_err = ce;
    R.fd_out = R.fd_err = -1;
    R.pid = -1;
}

static int
run_start(void)
{
    int po[2], pe[2];
    argv_buf_t a = { { NULL }, 0 };
    const char *verr;
    char cmd[1024];
    pid_t pid;

    if ((verr = validate_config()) != NULL) {
        tlog(C_ERR, "cannot start: %s", verr);
        return -1;
    }
    run_reset_stats();
    build_args(&a);
    R.protocol_udp = field_proto() == PROTO_UDP;
    R.reverse = fields[F_DIR].ival == DIR_DOWN;
    R.bidir = fields[F_DIR].ival == DIR_BIDIR;
    if (fields[F_LIMIT].ival == LIM_TIME)
        R.planned = fields[F_DURATION].ival + fields[F_OMIT].ival;

    if (pipe(po) < 0 || pipe(pe) < 0) {
        tlog(C_ERR, "pipe: %s", strerror(errno));
        av_free(&a);
        return -1;
    }
    pid = fork();
    if (pid < 0) {
        tlog(C_ERR, "fork: %s", strerror(errno));
        close(po[0]); close(po[1]); close(pe[0]); close(pe[1]);
        av_free(&a);
        return -1;
    }
    if (pid == 0) {
        int devnull = open("/dev/null", O_RDONLY);
        setpgid(0, 0);
        if (devnull >= 0) { dup2(devnull, 0); close(devnull); }
        dup2(po[1], 1);
        dup2(pe[1], 2);
        close(po[0]); close(po[1]); close(pe[0]); close(pe[1]);
        signal(SIGINT, SIG_DFL);
        signal(SIGPIPE, SIG_DFL);
        execvp(a.v[0], a.v);
        fprintf(stderr, "cannot execute %s: %s\n", a.v[0], strerror(errno));
        _exit(127);
    }
    close(po[1]);
    close(pe[1]);
    R.fd_out = po[0];
    R.fd_err = pe[0];
    fcntl(R.fd_out, F_SETFL, O_NONBLOCK);
    fcntl(R.fd_err, F_SETFL, O_NONBLOCK);
    R.pid = pid;
    R.state = ST_CONNECTING;
    gettimeofday(&R.t_start, NULL);
    format_command(cmd, sizeof(cmd));
    tlog(C_CMD, "$ %.180s", cmd);
    av_free(&a);
    return 0;
}

static void
run_stop(void)
{
    if (R.pid > 0 && (R.state == ST_RUNNING || R.state == ST_CONNECTING)) {
        kill(R.pid, SIGINT);
        R.state = ST_STOPPING;
        R.user_stopped = 1;
        gettimeofday(&R.t_stop_req, NULL);
        tlog(C_WARN, "stop requested, waiting for final report...");
    }
}

static int
run_active(void)
{
    return R.pid > 0;
}

/* Poll the child; returns 1 if anything changed. */
static int
run_poll(void)
{
    struct pollfd pf[2];
    int n = 0, changed = 0, status;

    if (R.pid <= 0)
        return 0;
    if (R.fd_out >= 0) { pf[n].fd = R.fd_out; pf[n].events = POLLIN; n++; }
    if (R.fd_err >= 0) { pf[n].fd = R.fd_err; pf[n].events = POLLIN; n++; }
    if (n && poll(pf, n, 0) > 0) {
        int i;
        for (i = 0; i < n; i++) {
            if (!(pf[i].revents & (POLLIN | POLLHUP | POLLERR)))
                continue;
            if (pf[i].fd == R.fd_out)
                consume(R.fd_out, &R.buf_out, &R.len_out, &R.cap_out, 0);
            else
                consume(R.fd_err, &R.buf_err, &R.len_err, &R.cap_err, 1);
            if (pf[i].revents & (POLLHUP | POLLERR)) {
                char probe;
                if (read(pf[i].fd, &probe, 0) == 0 || errno != EAGAIN) {
                    /* drained and closed */
                    if (pf[i].fd == R.fd_out) { close(R.fd_out); R.fd_out = -1; }
                    else { close(R.fd_err); R.fd_err = -1; }
                }
            }
            changed = 1;
        }
    }

    /* escalate if iperf3 does not honour SIGINT in time */
    if (R.state == ST_STOPPING) {
        struct timeval now;
        gettimeofday(&now, NULL);
        if (tv_diff(&now, &R.t_stop_req) > 4.0) {
            kill(R.pid, SIGKILL);
            tlog(C_ERR, "iperf3 did not stop, killed");
            R.t_stop_req = now;
        }
    }

    if (waitpid(R.pid, &status, WNOHANG) == R.pid) {
        /* drain whatever is left */
        if (R.fd_out >= 0) { consume(R.fd_out, &R.buf_out, &R.len_out, &R.cap_out, 0); close(R.fd_out); R.fd_out = -1; }
        if (R.fd_err >= 0) { consume(R.fd_err, &R.buf_err, &R.len_err, &R.cap_err, 1); close(R.fd_err); R.fd_err = -1; }
        if (R.len_out) { handle_json_line(R.buf_out); R.len_out = 0; }
        R.exit_code = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);
        R.pid = -1;
        if (R.error[0] || (R.exit_code != 0 && !R.have_end && !R.user_stopped)) {
            R.state = ST_ERROR;
            if (!R.error[0])
                snprintf(R.error, sizeof(R.error), "iperf3 exited with status %d", R.exit_code);
            tlog(C_ERR, "test failed (exit %d)", R.exit_code);
        } else {
            R.state = ST_DONE;
            tlog(C_OK, R.user_stopped ? "test stopped, partial results above" : "test complete");
        }
        changed = 1;
    }
    return changed;
}

/* ------------------------------------------------------------------------ */
/* Drawing                                                                   */
/* ------------------------------------------------------------------------ */

static int sel = F_HOST;        /* selected field */
static int form_scroll;
static char status_msg[256];
static int status_color = C_DIM;
static int show_help;

static void
set_status(int color, const char *fmt, ...)
{
    va_list ap;
    va_start(ap, fmt);
    vsnprintf(status_msg, sizeof(status_msg), fmt, ap);
    va_end(ap);
    status_color = color;
}

static void
draw_box(int y, int x, int h, int w, const char *title)
{
    int i;
    if (h < 2 || w < 2) return;
    attron(CP(C_BORDER));
    mvaddstr(y, x, G_TL);
    mvaddstr(y, x + w - 1, G_TR);
    mvaddstr(y + h - 1, x, G_BL);
    mvaddstr(y + h - 1, x + w - 1, G_BR);
    for (i = 1; i < w - 1; i++) {
        mvaddstr(y, x + i, G_H);
        mvaddstr(y + h - 1, x + i, G_H);
    }
    for (i = 1; i < h - 1; i++) {
        mvaddstr(y + i, x, G_V);
        mvaddstr(y + i, x + w - 1, G_V);
    }
    attroff(CP(C_BORDER));
    if (title) {
        attron(CP(C_SECTION) | A_BOLD);
        mvprintw(y, x + 2, " %s ", title);
        attroff(CP(C_SECTION) | A_BOLD);
    }
}

/* print clipped to width */
static void
putn(int y, int x, int w, const char *s)
{
    if (w <= 0) return;
    mvaddnstr(y, x, s, w);
}

static int
first_selectable(int from, int dir)
{
    int i = from;
    while (i >= 0 && i < NFIELDS) {
        if (fields[i].type != FT_SECTION && field_enabled(i))
            return i;
        i += dir;
    }
    return -1;
}

static void
draw_form(int y, int x, int h, int w)
{
    int i, row, label_w = 21;
    int inner = h - 2;
    int locked = run_active();
    char val[VAL_LEN + 32];

    draw_box(y, x, h, w, locked ? "Generator config [locked while running]" : "Generator config");

    /* keep selection visible: compute row index of sel */
    {
        int sel_row = 0;
        for (i = 0; i < NFIELDS && i != sel; i++) sel_row++;
        if (sel_row - form_scroll >= inner) form_scroll = sel_row - inner + 1;
        if (sel_row - form_scroll < 1) form_scroll = sel_row - 1;
        if (form_scroll < 0) form_scroll = 0;
    }

    for (i = form_scroll, row = 0; i < NFIELDS && row < inner; i++, row++) {
        field_t *f = &fields[i];
        int yy = y + 1 + row;
        if (f->type == FT_SECTION) {
            attron(CP(C_SECTION) | A_BOLD);
            mvaddstr(yy, x + 2, G_SEC);
            putn(yy, x + 4, w - 6, f->label);
            attroff(CP(C_SECTION) | A_BOLD);
            continue;
        }
        int en = field_enabled(i);
        field_value_str(i, val, sizeof(val));
        if (i == sel) {
            attron(CP(C_SEL) | A_BOLD);
            mvhline(yy, x + 1, ' ', w - 2);
        } else if (!en) {
            attron(CP(C_DIM));
        }
        putn(yy, x + 4, label_w, f->label);
        if (i != sel && en) attron(CP(C_VALUE));
        if (f->type == FT_CHOICE || f->type == FT_BOOL) {
            char tmp[VAL_LEN + 40];
            snprintf(tmp, sizeof(tmp), "%s %s %s", G_L, val, G_R);
            putn(yy, x + 4 + label_w, w - label_w - 6, en ? tmp : "n/a");
        } else {
            putn(yy, x + 4 + label_w, w - label_w - 6, en ? val : "n/a");
        }
        if (i != sel && en) attroff(CP(C_VALUE));
        attroff(CP(C_SEL) | A_BOLD | CP(C_DIM));
    }
    /* scroll hints */
    if (form_scroll > 0)
        mvaddstr(y, x + w - 4, G_UP);
    if (i < NFIELDS)
        mvaddstr(y + h - 1, x + w - 4, G_DN);
}

static void
draw_graph(int y, int x, int h, int w, double *hist, int color, const char *name, double now, double peak)
{
    int gw = w - 12, gh = h, col, r;
    int count = R.hist_n < HIST_LEN ? R.hist_n : HIST_LEN;
    int show = count < gw ? count : gw;
    double max = 0;
    char lbl[40], cur[32], pk[32];

    if (gh < 2 || gw < 4) return;
    for (col = 0; col < show; col++) {
        double v = hist[(R.hist_n - show + col) % HIST_LEN];
        if (v > max) max = v;
    }
    if (max <= 0) max = 1;
    max *= 1.1;

    /* y axis */
    attron(CP(C_DIM));
    fmt_rate_short(max, lbl, sizeof(lbl));
    putn(y, x, 11, lbl);
    fmt_rate_short(max / 2, lbl, sizeof(lbl));
    putn(y + gh / 2, x, 11, lbl);
    putn(y + gh - 1, x, 11, "     0  ");
    for (r = 0; r < gh; r++)
        mvaddstr(y + r, x + 11, G_V);
    attroff(CP(C_DIM));

    attron(CP(color));
    for (col = 0; col < show; col++) {
        double v = hist[(R.hist_n - show + col) % HIST_LEN];
        int eighths = (int)lround(v / max * gh * 8);
        for (r = 0; r < gh; r++) {
            int cell = eighths - (gh - 1 - r) * 8;
            if (cell <= 0) continue;
            if (cell > 8) cell = 8;
            mvaddstr(y + r, x + 12 + col, blocks[cell]);
        }
    }
    attroff(CP(color));

    fmt_rate(now, cur, sizeof(cur));
    fmt_rate(peak, pk, sizeof(pk));
    attron(CP(color) | A_BOLD);
    mvprintw(y, x + w - 34 > x + 12 ? x + w - 34 : x + 12, "%s now %s", name, cur);
    attroff(A_BOLD);
    mvprintw(y + 1, x + w - 34 > x + 12 ? x + w - 34 : x + 12, "   peak %s", pk);
    attroff(CP(color));
}

static void
draw_live(int y, int x, int h, int w)
{
    char t[64];
    int gy = y + 1, gh = h - 2;
    int show_tx = !R.reverse || R.bidir;
    int show_rx = R.reverse || R.bidir;

    snprintf(t, sizeof(t), "Live throughput (%d samples)", R.hist_n);
    draw_box(y, x, h, w, t);
    if (R.hist_n == 0) {
        attron(CP(C_DIM));
        mvaddstr(y + h / 2, x + (w - 36) / 2, run_active() ? "waiting for first interval..."
                 : "press F5 or r to start generating");
        attroff(CP(C_DIM));
        return;
    }
    if (show_tx && show_rx) {
        int h1 = gh / 2;
        draw_graph(gy, x + 1, h1, w - 2, R.tx_hist, C_TX, "TX", R.tx_now, R.tx_peak);
        draw_graph(gy + h1, x + 1, gh - h1, w - 2, R.rx_hist, C_RX, "RX", R.rx_now, R.rx_peak);
    } else if (show_tx) {
        draw_graph(gy, x + 1, gh, w - 2, R.tx_hist, C_TX, "TX", R.tx_now, R.tx_peak);
    } else {
        draw_graph(gy, x + 1, gh, w - 2, R.rx_hist, C_RX, "RX", R.rx_now, R.rx_peak);
    }
}

static void
draw_counters(int y, int x, int h, int w)
{
    char a[48], b[48];
    double el = 0;
    struct timeval now;
    int row = y + 1, cw = w - 4;

    draw_box(y, x, h, w, "Counters");
    if (R.state != ST_IDLE) {
        gettimeofday(&now, NULL);
        el = (R.pid > 0) ? tv_diff(&now, &R.t_start) : R.elapsed;
    }

    /* progress bar */
    {
        int bw = cw - 18;
        double frac = (R.planned > 0) ? el / R.planned : 0;
        int i, fill;
        if (frac > 1) frac = 1;
        if (R.state == ST_DONE && !R.user_stopped) frac = 1;
        fill = (int)(frac * bw);
        mvprintw(row, x + 2, "%6.1fs ", el);
        attron(CP(R.state == ST_ERROR ? C_ERR : C_OK));
        for (i = 0; i < bw; i++)
            mvaddstr(row, x + 10 + i, i < fill ? G_FULL : G_LIGHT);
        attroff(CP(R.state == ST_ERROR ? C_ERR : C_OK));
        if (R.planned > 0)
            mvprintw(row, x + 11 + bw, "%3.0f%%", frac * 100);
        else
            mvprintw(row, x + 11 + bw, " --");
        row++;
    }

    fmt_bytes(R.tx_bytes, a, sizeof(a));
    fmt_bytes(R.rx_bytes, b, sizeof(b));
    attron(CP(C_TX)); mvprintw(row, x + 2, "TX bytes  %-14s", a); attroff(CP(C_TX));
    attron(CP(C_RX)); mvprintw(row, x + 2 + cw / 2, "RX bytes  %s", b); attroff(CP(C_RX));
    row++;
    if (R.protocol_udp) {
        attron(CP(C_TX)); mvprintw(row, x + 2, "TX pkts   %-14ld", R.tx_packets); attroff(CP(C_TX));
        attron(CP(C_RX)); mvprintw(row, x + 2 + cw / 2, "RX pkts   %ld", R.rx_packets); attroff(CP(C_RX));
        row++;
        if (R.have_rx_udp || R.have_end) {
            double jit = R.have_end ? R.end_jitter : R.jitter_ms;
            double loss = R.have_end ? R.end_lost_pct : R.lost_pct;
            attron(CP(loss > 0 ? C_WARN : C_OK));
            mvprintw(row, x + 2, "Jitter    %.3f ms", jit);
            mvprintw(row, x + 2 + cw / 2, "Loss      %.3f %%", loss);
            attroff(CP(loss > 0 ? C_WARN : C_OK));
        } else {
            attron(CP(C_DIM));
            mvprintw(row, x + 2, "Jitter/loss reported by receiver at end of test");
            attroff(CP(C_DIM));
        }
    } else {
        long rt = R.have_end ? R.end_retrans : R.retrans;
        attron(CP(rt ? C_WARN : C_OK));
        mvprintw(row, x + 2, "Retrans   %ld", rt);
        attroff(CP(rt ? C_WARN : C_OK));
        if (R.nstreams && R.streams[0].rtt_ms > 0)
            mvprintw(row, x + 2 + cw / 2, "RTT(s0)   %.2f ms", R.streams[0].rtt_ms);
        row++;
        if (R.nstreams && R.streams[0].cwnd > 0) {
            fmt_bytes(R.streams[0].cwnd, a, sizeof(a));
            mvprintw(row, x + 2, "cwnd(s0)  %s", a);
        }
    }
    row++;
    if (R.have_end) {
        fmt_rate(R.end_tx_bps, a, sizeof(a));
        fmt_rate(R.end_rx_bps, b, sizeof(b));
        attron(A_BOLD);
        if (!R.reverse || R.bidir) { attron(CP(C_TX)); mvprintw(row, x + 2, "Final TX %s", a); attroff(CP(C_TX)); }
        if (R.reverse || R.bidir) { attron(CP(C_RX)); mvprintw(row, x + 2 + cw / 2, "Final RX %s", b); attroff(CP(C_RX)); }
        attroff(A_BOLD);
        row++;
        if (row < y + h - 1)
            mvprintw(row, x + 2, "CPU local %.1f%%  remote %.1f%%", R.cpu_local, R.cpu_remote);
    } else if (R.hist_n > 0 && el > 0) {
        double div = R.elapsed > 0 ? R.elapsed : el;
        fmt_rate(R.tx_bytes * 8 / div, a, sizeof(a));
        fmt_rate(R.rx_bytes * 8 / div, b, sizeof(b));
        if (!R.reverse || R.bidir) { attron(CP(C_TX)); mvprintw(row, x + 2, "Avg TX  %s", a); attroff(CP(C_TX)); }
        if (R.reverse || R.bidir) { attron(CP(C_RX)); mvprintw(row, x + 2 + cw / 2, "Avg RX  %s", b); attroff(CP(C_RX)); }
    }
}

static void
draw_streams(int y, int x, int h, int w)
{
    int i, row = y + 2;
    char r[32], b[32];
    draw_box(y, x, h, w, "Flows");
    attron(A_UNDERLINE);
    if (R.protocol_udp)
        mvprintw(y + 1, x + 2, "%-5s %-3s %16s %11s %9s %9s", "sock", "dir", "rate", "bytes", "jitter", "loss%");
    else
        mvprintw(y + 1, x + 2, "%-5s %-3s %16s %11s %7s %9s", "sock", "dir", "rate", "bytes", "retr", "rtt ms");
    attroff(A_UNDERLINE);
    for (i = 0; i < R.nstreams && row < y + h - 1; i++, row++) {
        stream_stat_t *s = &R.streams[i];
        fmt_rate(s->bps, r, sizeof(r));
        fmt_bytes(s->bytes, b, sizeof(b));
        attron(CP(s->sender ? C_TX : C_RX));
        if (R.protocol_udp)
            if (s->sender)
                mvprintw(row, x + 2, "%-5d %-3s %16s %11s %9s %9s", s->socket, "TX", r, b, "-", "-");
            else
                mvprintw(row, x + 2, "%-5d %-3s %16s %11s %9.3f %9.3f", s->socket, "RX", r, b,
                         s->jitter_ms, s->lost_pct);
        else
            if (s->sender)
                mvprintw(row, x + 2, "%-5d %-3s %16s %11s %7ld %9.2f", s->socket, "TX", r, b, s->retrans, s->rtt_ms);
            else
                mvprintw(row, x + 2, "%-5d %-3s %16s %11s %7s %9s", s->socket, "RX", r, b, "-", "-");
        attroff(CP(s->sender ? C_TX : C_RX));
    }
    if (i < R.nstreams) {
        attron(CP(C_DIM));
        mvprintw(y + h - 1, x + w - 16, " +%d more ", R.nstreams - i);
        attroff(CP(C_DIM));
    }
}

static void
draw_log(int y, int x, int h, int w)
{
    int lines = h - 2, tw = w - 4, k, row;
    draw_box(y, x, h, w, "Event log");
    if (tw <= 10)
        return;
    /* walk backwards from the newest entry, wrapping long lines */
    row = y + h - 2;
    for (k = 0; k < log_count && row > y; k++) {
        int idx = (log_head - 1 - k + LOG_LEN) % LOG_LEN;
        const char *t = log_lines[idx].text;
        int len = (int)strlen(t);
        int first_w = tw, cont_w = tw - 9;     /* continuation lines indent past the timestamp */
        int nrows = 1, r;
        if (len > first_w)
            nrows += (len - first_w + cont_w - 1) / cont_w;
        attron(CP(log_lines[idx].color));
        for (r = nrows - 1; r >= 0 && row > y; r--, row--) {
            if (r == 0)
                putn(row, x + 2, first_w, t);
            else
                putn(row, x + 2 + 9, cont_w, t + first_w + (r - 1) * cont_w);
        }
        attroff(CP(log_lines[idx].color));
    }
    (void)lines;
}

static void
draw_keybar(int y, int cols)
{
    static const char *keys[][2] = {
        { "F5/r", "Run" }, { "s", "Stop" }, { "Up/Dn", "Select" },
        { "Lt/Rt", "Change" }, { "Enter", "Edit" }, { "p", "Presets" },
        { "w", "Save" }, { "o", "Open" }, { "d", "Defaults" }, { "?", "Help" }, { "q", "Quit" },
    };
    int i, x = 0;
    move(y, 0);
    clrtoeol();
    for (i = 0; i < (int)(sizeof(keys) / sizeof(keys[0])) && x < cols - 10; i++) {
        attron(CP(C_KEY) | A_BOLD);
        mvprintw(y, x, "%s", keys[i][0]);
        attroff(CP(C_KEY) | A_BOLD);
        x += (int)strlen(keys[i][0]);
        mvprintw(y, x, " %s  ", keys[i][1]);
        x += (int)strlen(keys[i][1]) + 3;
    }
}

static void
draw_help(int rows, int cols)
{
    static const char *lines[] = {
        "iperf3-tui " TUI_VERSION " - traffic generator console for iperf3",
        "",
        "  Up/Down, j/k, PgUp/PgDn   move between settings (dimmed ones do not apply)",
        "  Left/Right, Space         cycle a choice or toggle a switch",
        "  Enter                     edit a text/number value (Esc cancels)",
        "  F5 or r                   start the test with the current settings",
        "  s or F6                   stop a running test (final report is still collected)",
        "  p                         load a built-in preset (VoIP, PPS stress, jumbo, ...)",
        "  w / o                     save / open a named profile (~/.config/iperf3-tui)",
        "  d                         reset all settings to defaults",
        "  q or F10                  quit (stops a running test first)",
        "",
        "Traffic is generated by iperf3 itself; the remote side must run 'iperf3 -s'.",
        "Custom payload patterns need an iperf3 with --payload-pattern on the sending side",
        "(both ends for download/bidirectional tests).",
        "",
        "Press any key to close this help.",
    };
    int n = (int)(sizeof(lines) / sizeof(lines[0])), i, w = 86, h = n + 2;
    int y = (rows - h) / 2, x = (cols - w) / 2;
    for (i = 0; i < h; i++)
        mvhline(y + i, x, ' ', w);
    draw_box(y, x, h, w, "Help");
    for (i = 0; i < n; i++)
        putn(y + 1 + i, x + 2, w - 4, lines[i]);
}

static void
draw_all(void)
{
    int rows, cols, left_w, right_x, right_w;
    char clock[16], cmd[1024];
    time_t now = time(NULL);
    struct tm tm;

    getmaxyx(stdscr, rows, cols);
    erase();
    if (rows < MIN_ROWS || cols < MIN_COLS) {
        mvprintw(rows / 2, 0, "Terminal is %dx%d; iperf3-tui needs at least %dx%d.", cols, rows, MIN_COLS, MIN_ROWS);
        refresh();
        return;
    }

    /* title bar */
    {
        static const int sc[] = { C_DIM, C_WARN, C_OK, C_WARN, C_OK, C_ERR };
        char target[VAL_LEN + 16];
        int tx;
        localtime_r(&now, &tm);
        strftime(clock, sizeof(clock), "%H:%M:%S", &tm);
        attron(CP(C_TITLE) | A_BOLD);
        mvhline(0, 0, ' ', cols);
        mvprintw(0, 1, "iperf3-tui %s Traffic Generator", G_DOT);
        snprintf(target, sizeof(target), "target %s:%d", fields[F_HOST].sval, fields[F_PORT].ival);
        tx = cols - 24 - (int)strlen(target);
        if (tx < 36) tx = 36;
        putn(0, tx, cols - 24 - tx, target);
        mvprintw(0, cols - 9, "%s", clock);
        attroff(CP(C_TITLE) | A_BOLD);
        attron(A_REVERSE | A_BOLD | CP(sc[R.state]));
        mvprintw(0, cols - 22, " %-10s ", state_names[R.state]);
        attroff(A_REVERSE | A_BOLD | CP(sc[R.state]));
    }

    left_w = cols * 2 / 5;
    if (left_w < 52) left_w = 52;
    right_x = left_w;
    right_w = cols - left_w;

    {
        int body_h = rows - 4;                  /* title, help line, cmd line, keybar */
        int live_h = body_h * 45 / 100;
        int cnt_h = 8;
        int flow_h = (body_h - live_h - cnt_h) / 2;
        int log_h = body_h - live_h - cnt_h - flow_h;
        int ytop = 1;

        draw_form(ytop, 0, body_h, left_w);
        draw_live(ytop, right_x, live_h, right_w);
        draw_counters(ytop + live_h, right_x, cnt_h, right_w);
        draw_streams(ytop + live_h + cnt_h, right_x, flow_h, right_w);
        draw_log(ytop + live_h + cnt_h + flow_h, right_x, log_h, right_w);
    }

    /* field help / status line */
    if (status_msg[0]) {
        attron(CP(status_color) | A_BOLD);
        putn(rows - 3, 1, cols - 2, status_msg);
        attroff(CP(status_color) | A_BOLD);
    } else if (fields[sel].help) {
        attron(CP(C_DIM));
        putn(rows - 3, 1, cols - 2, fields[sel].help);
        attroff(CP(C_DIM));
    }

    /* command preview */
    format_command(cmd, sizeof(cmd));
    attron(CP(C_CMD));
    mvaddstr(rows - 2, 1, "$ ");
    putn(rows - 2, 3, cols - 4, cmd);
    attroff(CP(C_CMD));

    draw_keybar(rows - 1, cols);
    if (show_help)
        draw_help(rows, cols);
    refresh();
}

/* ------------------------------------------------------------------------ */
/* Input                                                                     */
/* ------------------------------------------------------------------------ */

/* Simple single-line editor. Returns 1 if committed, 0 if cancelled. */
static int
edit_line(int y, int x, int w, const char *prompt, char *buf, size_t buflen)
{
    char work[VAL_LEN];
    int len, pos, ch, off = 0, pw = (int)strlen(prompt);

    snprintf(work, sizeof(work), "%s", buf);
    len = pos = (int)strlen(work);
    curs_set(1);
    timeout(-1);
    for (;;) {
        int vis = w - pw - 1;
        if (pos - off > vis) off = pos - vis;
        if (pos < off) off = pos;
        attron(CP(C_SEL));
        mvhline(y, x, ' ', w);
        mvaddstr(y, x, prompt);
        mvaddnstr(y, x + pw, work + off, vis);
        attroff(CP(C_SEL));
        move(y, x + pw + pos - off);
        refresh();
        ch = getch();
        if (ch == 27) { curs_set(0); timeout(100); return 0; }
        if (ch == '\n' || ch == '\r' || ch == KEY_ENTER) break;
        if ((ch == KEY_BACKSPACE || ch == 127 || ch == 8) && pos > 0) {
            memmove(work + pos - 1, work + pos, len - pos + 1);
            pos--; len--;
        } else if (ch == KEY_DC && pos < len) {
            memmove(work + pos, work + pos + 1, len - pos);
            len--;
        } else if (ch == KEY_LEFT && pos > 0) pos--;
        else if (ch == KEY_RIGHT && pos < len) pos++;
        else if (ch == KEY_HOME || ch == 1) pos = 0;
        else if (ch == KEY_END || ch == 5) pos = len;
        else if (ch == 21) { work[0] = '\0'; pos = len = 0; }   /* ^U */
        else if (ch >= 32 && ch < 256 && ch != 127 && len + 1 < (int)sizeof(work) && len + 1 < (int)buflen) {
            memmove(work + pos + 1, work + pos, len - pos + 1);
            work[pos++] = (char)ch;
            len++;
        }
    }
    curs_set(0);
    timeout(100);
    snprintf(buf, buflen, "%s", work);
    return 1;
}

static void
edit_field(int i)
{
    field_t *f = &fields[i];
    int rows, cols;
    char buf[VAL_LEN], prompt[64];

    getmaxyx(stdscr, rows, cols);
    snprintf(prompt, sizeof(prompt), " %s: ", f->label);
    if (f->type == FT_INT)
        snprintf(buf, sizeof(buf), "%d", f->ival);
    else
        snprintf(buf, sizeof(buf), "%s", f->sval);
    if (!edit_line(rows - 3, 0, cols, prompt, buf, sizeof(buf)))
        return;
    if (f->type == FT_INT) {
        char *e;
        long v = strtol(buf, &e, 10);
        if (*buf == '\0' || *e || v < f->min || v > f->max) {
            set_status(C_ERR, "%s must be a whole number between %ld and %ld", f->label, f->min, f->max);
            return;
        }
        f->ival = (int)v;
    } else {
        /* trim */
        char *s = buf, *e;
        while (isspace((unsigned char)*s)) s++;
        e = s + strlen(s);
        while (e > s && isspace((unsigned char)e[-1])) *--e = '\0';
        if ((i == F_RATE && !valid_rate(s)) || ((i == F_LEN || i == F_WINDOW || i == F_AMOUNT) && !valid_size(s))) {
            set_status(C_ERR, "'%s' is not a valid value for %s", s, f->label);
            return;
        }
        snprintf(f->sval, VAL_LEN, "%s", s);
    }
    set_status(C_OK, "%s updated", f->label);
}

static void
cycle_field(int i, int dir)
{
    field_t *f = &fields[i];
    if (f->type == FT_CHOICE || f->type == FT_BOOL) {
        f->ival = (f->ival + dir + f->nchoices) % f->nchoices;
    } else if (f->type == FT_INT) {
        long step = (i == F_PORT || i == F_CPORT) ? 1 : (i == F_CONNTO ? 500 : 1);
        long v = f->ival + dir * step;
        if (v < f->min) v = f->min;
        if (v > f->max) v = f->max;
        f->ival = (int)v;
    }
    /* switching protocol can make the selected field irrelevant */
    if (!field_enabled(sel)) {
        int n = first_selectable(sel, 1);
        sel = n >= 0 ? n : first_selectable(sel, -1);
    }
}

static void
preset_menu(void)
{
    int rows, cols, i, cur = 0, ch, w = 50, h = NPRESETS + 4;
    getmaxyx(stdscr, rows, cols);
    timeout(-1);
    for (;;) {
        int y = (rows - h) / 2, x = (cols - w) / 2;
        for (i = 0; i < h; i++) mvhline(y + i, x, ' ', w);
        draw_box(y, x, h, w, "Presets");
        for (i = 0; i < NPRESETS; i++) {
            if (i == cur) attron(CP(C_SEL) | A_BOLD);
            mvhline(y + 1 + i, x + 1, ' ', w - 2);
            mvprintw(y + 1 + i, x + 2, "%2d  %s", i + 1, presets[i].name);
            if (i == cur) attroff(CP(C_SEL) | A_BOLD);
        }
        attron(CP(C_DIM));
        mvprintw(y + h - 2, x + 2, "Enter apply  Esc cancel  (host/port kept)");
        attroff(CP(C_DIM));
        refresh();
        ch = getch();
        if (ch == KEY_UP || ch == 'k') cur = (cur + NPRESETS - 1) % NPRESETS;
        else if (ch == KEY_DOWN || ch == 'j') cur = (cur + 1) % NPRESETS;
        else if (ch == 27 || ch == 'q') break;
        else if (ch == '\n' || ch == '\r' || ch == KEY_ENTER) {
            apply_preset(cur);
            set_status(C_OK, "Preset applied: %s", presets[cur].name);
            break;
        }
    }
    timeout(100);
}

static void
prompt_profile(int save)
{
    int rows, cols;
    char name[VAL_LEN] = "", msg[PATH_MAX + 128], avail[512];
    getmaxyx(stdscr, rows, cols);
    if (!save) {
        list_profiles(avail, sizeof(avail));
        set_status(C_DIM, "Profiles: %s", avail[0] ? avail : "(none saved yet)");
        draw_all();
    }
    if (!edit_line(rows - 2, 0, cols, save ? " Save profile as: " : " Open profile: ", name, sizeof(name)) || !name[0]) {
        set_status(C_DIM, "cancelled");
        return;
    }
    if (save) {
        if (save_profile(name, msg, sizeof(msg)) == 0)
            set_status(C_OK, "Saved profile to %s", msg);
        else
            set_status(C_ERR, "%s", msg);
    } else {
        if (load_profile(name, msg, sizeof(msg)) == 0) {
            set_status(C_OK, "%s", msg);
            sel = first_selectable(F_HOST, 1);
        } else
            set_status(C_ERR, "%s", msg);
    }
}

/* ------------------------------------------------------------------------ */
/* main                                                                      */
/* ------------------------------------------------------------------------ */

static volatile sig_atomic_t got_term;

static void
on_term(int sig)
{
    (void)sig;
    got_term = 1;
}

static void
usage(FILE *fp)
{
    fprintf(fp,
            "Usage: iperf3-tui [options]\n"
            "Interactive traffic generator front end for iperf3.\n\n"
            "  -c, --client HOST      preset the server host\n"
            "  -p, --port PORT        preset the server port (default 5201)\n"
            "  -P, --profile NAME     load a saved profile at startup\n"
            "  -I, --iperf3 PATH      iperf3 binary to run (default: next to this program, then $PATH)\n"
            "      --print-command    print the iperf3 command for the given options/profile and exit\n"
            "  -h, --help             show this help\n"
            "  -v, --version          show version\n");
}

static void
locate_iperf3(const char *argv0)
{
    const char *env = getenv("IPERF3_BIN");
    if (env && *env) {
        snprintf(iperf3_path, sizeof(iperf3_path), "%s", env);
        return;
    }
    if (strchr(argv0, '/')) {
        char cand[PATH_MAX];
        const char *slash = strrchr(argv0, '/');
        snprintf(cand, sizeof(cand), "%.*s/iperf3", (int)(slash - argv0), argv0);
        if (access(cand, X_OK) == 0) {
            snprintf(iperf3_path, sizeof(iperf3_path), "%s", cand);
            return;
        }
    }
    snprintf(iperf3_path, sizeof(iperf3_path), "iperf3");
}

int
main(int argc, char **argv)
{
    static struct option longopts[] = {
        { "client", required_argument, NULL, 'c' },
        { "port", required_argument, NULL, 'p' },
        { "profile", required_argument, NULL, 'P' },
        { "iperf3", required_argument, NULL, 'I' },
        { "print-command", no_argument, NULL, 1000 },
        { "help", no_argument, NULL, 'h' },
        { "version", no_argument, NULL, 'v' },
        { NULL, 0, NULL, 0 }
    };
    int opt, quit = 0, print_only = 0;
    const char *profile = NULL;
    struct sigaction sa;
    char msg[PATH_MAX + 128];

    setlocale(LC_ALL, "");
    init_glyphs();
    set_defaults();
    locate_iperf3(argv[0]);

    while ((opt = getopt_long(argc, argv, "c:p:P:I:hv", longopts, NULL)) != -1) {
        switch (opt) {
        case 'c': snprintf(fields[F_HOST].sval, VAL_LEN, "%s", optarg); break;
        case 'p':
            if (set_field_from_str("port", optarg) < 0) {
                fprintf(stderr, "iperf3-tui: invalid port '%s'\n", optarg);
                return 1;
            }
            break;
        case 'P': profile = optarg; break;
        case 'I': snprintf(iperf3_path, sizeof(iperf3_path), "%s", optarg); break;
        case 1000: print_only = 1; break;
        case 'v': printf("iperf3-tui %s\n", TUI_VERSION); return 0;
        case 'h': usage(stdout); return 0;
        default: usage(stderr); return 1;
        }
    }
    if (profile) {
        char host[VAL_LEN];
        int port = fields[F_PORT].ival;
        snprintf(host, sizeof(host), "%s", fields[F_HOST].sval);
        if (load_profile(profile, msg, sizeof(msg)) < 0) {
            fprintf(stderr, "iperf3-tui: %s\n", msg);
            return 1;
        }
        /* explicit -c / -p on the command line win over the profile */
        for (int i = 1; i < argc; i++) {
            if (!strcmp(argv[i], "-c") || !strcmp(argv[i], "--client"))
                snprintf(fields[F_HOST].sval, VAL_LEN, "%s", host);
            if (!strcmp(argv[i], "-p") || !strcmp(argv[i], "--port"))
                fields[F_PORT].ival = port;
        }
    }
    if (print_only) {
        char cmd[2048];
        const char *e = validate_config();
        format_command(cmd, sizeof(cmd));
        printf("%s\n", cmd);
        if (e) {
            fprintf(stderr, "iperf3-tui: warning: %s\n", e);
            return 2;
        }
        return 0;
    }
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO)) {
        fprintf(stderr, "iperf3-tui: needs an interactive terminal\n");
        return 1;
    }

    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = on_term;
    sigaction(SIGTERM, &sa, NULL);
    sigaction(SIGHUP, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    run_reset_stats();
    initscr();
    cbreak();
    noecho();
    keypad(stdscr, TRUE);
    curs_set(0);
#ifdef NCURSES_VERSION
    set_escdelay(25);
#endif
    timeout(100);
    init_colors();

    tlog(C_DIM, "iperf3-tui %s ready, engine: %s", TUI_VERSION, iperf3_path);
    if (profile)
        tlog(C_OK, "profile '%s' loaded", profile);
    sel = first_selectable(F_HOST, 1);

    while (!quit) {
        int ch;
        run_state_t before = R.state;
        run_poll();
        if (before != ST_ERROR && R.state == ST_ERROR)
            set_status(C_ERR, "Test failed: %s", R.error);
        draw_all();
        if (got_term) {
            if (run_active()) {
                run_stop();
                got_term = 0;
            } else
                break;
        }
        ch = getch();
        if (ch == ERR)
            continue;
        if (show_help) { show_help = 0; continue; }
        if (ch != KEY_RESIZE)
            status_msg[0] = '\0';

        switch (ch) {
        case KEY_RESIZE:
            break;
        case KEY_UP: case 'k': {
            int n = first_selectable(sel - 1, -1);
            if (n >= 0) sel = n;
            break;
        }
        case KEY_DOWN: case 'j': case '\t': {
            int n = first_selectable(sel + 1, 1);
            if (n >= 0) sel = n;
            break;
        }
        case KEY_PPAGE: {
            int k, n = sel;
            for (k = 0; k < 8; k++) { int m = first_selectable(n - 1, -1); if (m < 0) break; n = m; }
            sel = n;
            break;
        }
        case KEY_NPAGE: {
            int k, n = sel;
            for (k = 0; k < 8; k++) { int m = first_selectable(n + 1, 1); if (m < 0) break; n = m; }
            sel = n;
            break;
        }
        case KEY_LEFT: case 'h': case KEY_RIGHT: case 'l': case ' ':
            if (run_active()) { set_status(C_WARN, "Settings are locked while a test is running (press s to stop)"); break; }
            if (fields[sel].type == FT_TEXT) { set_status(C_DIM, "Press Enter to edit this value"); break; }
            cycle_field(sel, (ch == KEY_LEFT || ch == 'h') ? -1 : 1);
            break;
        case '\n': case '\r': case KEY_ENTER:
            if (run_active()) { set_status(C_WARN, "Settings are locked while a test is running (press s to stop)"); break; }
            if (fields[sel].type == FT_TEXT || fields[sel].type == FT_INT)
                edit_field(sel);
            else
                cycle_field(sel, 1);
            break;
        case KEY_F(5): case 'r': case 'R':
            if (run_active()) { set_status(C_WARN, "A test is already running"); break; }
            if (run_start() < 0)
                set_status(C_ERR, "%s", validate_config() ? validate_config() : "could not start iperf3, see event log");
            break;
        case KEY_F(6): case 's': case 'S':
            if (run_active()) run_stop();
            else set_status(C_DIM, "No test is running");
            break;
        case 'p': case 'P':
            if (run_active()) { set_status(C_WARN, "Stop the running test before loading a preset"); break; }
            preset_menu();
            if (!field_enabled(sel)) sel = first_selectable(F_HOST, 1);
            break;
        case 'w': case 'W':
            prompt_profile(1);
            break;
        case 'o': case 'O':
            if (run_active()) { set_status(C_WARN, "Stop the running test before opening a profile"); break; }
            prompt_profile(0);
            break;
        case 'd': case 'D':
            if (run_active()) break;
            {
                char host[VAL_LEN];
                int port = fields[F_PORT].ival;
                snprintf(host, sizeof(host), "%s", fields[F_HOST].sval);
                set_defaults();
                snprintf(fields[F_HOST].sval, VAL_LEN, "%s", host);
                fields[F_PORT].ival = port;
                set_status(C_OK, "Settings reset to defaults (host/port kept)");
            }
            break;
        case '?': case KEY_F(1):
            show_help = 1;
            break;
        case 'q': case 'Q': case KEY_F(10):
            if (run_active()) {
                run_stop();
                set_status(C_WARN, "Stopping test; press q again once it has finished to quit");
            } else
                quit = 1;
            break;
        default:
            break;
        }
    }

    if (run_active()) {
        kill(R.pid, SIGINT);
        usleep(300000);
        if (waitpid(R.pid, NULL, WNOHANG) == 0) {
            kill(R.pid, SIGKILL);
            waitpid(R.pid, NULL, 0);
        }
    }
    endwin();
    free(R.buf_out);
    free(R.buf_err);
    return 0;
}
