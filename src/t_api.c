/*
 * iperf, Copyright (c) 2017-2020, The Regents of the University of
 * California, through Lawrence Berkeley National Laboratory (subject
 * to receipt of any required approvals from the U.S. Dept. of
 * Energy).  All rights reserved.
 *
 * If you have questions about your rights to use or distribute this
 * software, please contact Berkeley Lab's Technology Transfer
 * Department at TTD@lbl.gov.
 *
 * NOTICE.  This software is owned by the U.S. Department of Energy.
 * As such, the U.S. Government has been granted for itself and others
 * acting on its behalf a paid-up, nonexclusive, irrevocable,
 * worldwide license in the Software to reproduce, prepare derivative
 * works, and perform publicly and display publicly.  Beginning five
 * (5) years after the date permission to assert copyright is obtained
 * from the U.S. Department of Energy, and subject to any subsequent
 * five (5) year renewals, the U.S. Government is granted for itself
 * and others acting on its behalf a paid-up, nonexclusive,
 * irrevocable, worldwide license in the Software to reproduce,
 * prepare derivative works, distribute copies to the public, perform
 * publicly and display publicly, and to permit others to do so.
 *
 * This code is distributed under a BSD style license, see the LICENSE
 * file for complete information.
 */


#include <assert.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "iperf.h"
#include "iperf_api.h"

#include "version.h"

#include "units.h"
#include "iperf_util.h"

int test_iperf_set_test_bind_port(struct iperf_test *test)
{
    int port;
    port = iperf_get_test_bind_port(test);
    iperf_set_test_bind_port(test, 5202);
    port = iperf_get_test_bind_port(test);
    assert(port == 5202);
    return 0;
}

int test_iperf_set_mss(struct iperf_test *test)
{
    int mss = iperf_get_test_mss(test);
    iperf_set_test_mss(test, 535);
    mss = iperf_get_test_mss(test);
    assert(mss == 535);
    return 0;
}

int test_payload_pattern(struct iperf_test *test)
{
    unsigned char *pat = NULL;
    unsigned char buf[10];
    size_t len = 0;
    char *spec;

    assert(parse_payload_pattern("hex:DEad:be-ef", &pat, &len) == 0);
    assert(len == 4 && pat[0] == 0xde && pat[1] == 0xad && pat[2] == 0xbe && pat[3] == 0xef);
    fill_with_user_pattern(buf, sizeof(buf), pat, len);
    assert(buf[4] == 0xde && buf[9] == 0xad);
    spec = payload_pattern_to_hex_spec(pat, len);
    assert(spec != NULL && strcmp(spec, "hex:deadbeef") == 0);
    free(spec);
    free(pat);

    assert(parse_payload_pattern("hex:0x00ff", &pat, &len) == 0 && len == 2 && pat[1] == 0xff);
    free(pat);
    assert(parse_payload_pattern("text:AB", &pat, &len) == 0 && len == 2 && pat[0] == 'A');
    free(pat);

    /* rejects: odd digit count, split nibble, bad digits, empty, no prefix */
    assert(parse_payload_pattern("hex:abc", &pat, &len) < 0);
    assert(parse_payload_pattern("hex:a:bc", &pat, &len) < 0);
    assert(parse_payload_pattern("hex:zz", &pat, &len) < 0);
    assert(parse_payload_pattern("hex:", &pat, &len) < 0);
    assert(parse_payload_pattern("text:", &pat, &len) < 0);
    assert(parse_payload_pattern("deadbeef", &pat, &len) < 0);

    assert(iperf_set_test_payload_pattern(test, "text:xyz") == 0);
    assert(iperf_set_test_payload_pattern(test, "hex:1") < 0);
    assert(iperf_set_test_payload_pattern(test, NULL) == 0);
    return 0;
}

int
main(int argc, char **argv)
{
    const char *ver;
    struct iperf_test *test;
    int sint, gint;

    ver = iperf_get_iperf_version();
    assert(strcmp(ver, IPERF_VERSION) == 0);

    test = iperf_new_test();
    assert(test != NULL);

    iperf_defaults(test);

    sint = 10;
    iperf_set_test_connect_timeout(test, sint);
    gint = iperf_get_test_connect_timeout(test);
    assert(sint == gint);

    int ret;
    ret = test_iperf_set_test_bind_port(test);

    ret += test_iperf_set_mss(test);

    ret += test_payload_pattern(test);

    iperf_free_test(test);

    if (ret != 0)
    {
        return -1;
    }

    return 0;
}
