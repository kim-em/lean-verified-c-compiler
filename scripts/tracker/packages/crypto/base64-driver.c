/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/base64-driver.c: the software
 * tracker's driver for Brad Conte's crypto-algorithms Base64
 * (docs/TRACKER.md, Packages). Written from the library's header
 * (base64.h), not from its code; nothing was copied from it.
 *
 * It encodes the six nonempty prefixes of "foobar" (the test vectors of RFC 4648,
 * section 10), prints each encoding, decodes it back, and exits 1 if an
 * encoding differs from the RFC's or a decoding from its input. It prints
 * with putchar only (no string literal and no variadic call, so the
 * driver itself is inside lean-cc's intake).
 */
#include <stddef.h>
#include <stdio.h>
#include "base64.h"

static const unsigned char in[6] = {'f', 'o', 'o', 'b', 'a', 'r'};
/* The RFC's encodings of the prefixes of length 1 to 6, each padded to a
   multiple of 4 with '=', one after the other (the one of length LEN at
   offset at[LEN - 1]). */
static const unsigned char want[36] = {
  'Z', 'g', '=', '=',
  'Z', 'm', '8', '=',
  'Z', 'm', '9', 'v',
  'Z', 'm', '9', 'v', 'Y', 'g', '=', '=',
  'Z', 'm', '9', 'v', 'Y', 'm', 'E', '=',
  'Z', 'm', '9', 'v', 'Y', 'm', 'F', 'y',
};
static const int at[6] = {0, 4, 8, 12, 20, 28};

int main(void) {
  unsigned char enc[16] = {0};
  unsigned char dec[16] = {0};
  int failed = 0;
  size_t len, n, m, i;
  for (len = 1; len <= 6; len++) {
    /* Fresh bytes, none of them a correct output, before each case. */
    for (i = 0; i < 16; i++)
      enc[i] = dec[i] = 0xff;
    n = base64_encode(in, enc, len, 0);
    /* A wrong length ends the run before it is used to index. */
    if (n != (len + 2) / 3 * 4)
      return 1;
    for (i = 0; i < n; i++)
      putchar(enc[i]);
    putchar('\n');
    for (i = 0; i < n && i < 8; i++)
      if (enc[i] != want[at[len - 1] + i])
        failed = 1;
    m = base64_decode(enc, dec, n);
    if (m != len)
      failed = 1;
    for (i = 0; i < m && i < len; i++)
      if (dec[i] != in[i])
        failed = 1;
  }
  return failed;
}
