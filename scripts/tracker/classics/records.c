/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * scripts/tracker/classics/records.c: a checksum of an array of
 * fixed-size records, each record read through a byte pointer
 * converted back to a pointer to the record (software tracker,
 * docs/TRACKER.md).
 *
 * The last bounds demo: the conversion of a byte pointer to a pointer to
 * a structure of a stricter alignment (C17 6.3.2.3p7; the address is a
 * record's, so it is aligned), which the intake refused whatever the
 * value until #755 PR 3 (Slice.checkCompCast); with it, the bounds
 * unblocker was finished. It prints with putchar.
 */
#include <stdio.h>

struct rec {
  unsigned key;
  unsigned val;
};

static const char hex[] = "0123456789abcdef";

/* The bytes of one record: a character view of it (C17 6.3.2.3p7). */
static const unsigned char *bytes_of(const struct rec *r) { return (const unsigned char *)r; }

/* Each record read back through its character view, the conversion back
   giving a pointer to the record (C17 6.3.2.3p7). */
static unsigned checksum(const struct rec *recs, int n) {
  unsigned s = 0;
  int i;
  for (i = 0; i < n; i++) {
    const unsigned char *b = bytes_of(&recs[i]);
    const struct rec *r = (const struct rec *)b;
    s = (s << 7 | s >> 25) ^ (r->key * 31u + r->val);
  }
  return s;
}

int main(void) {
  struct rec recs[6] = {0};
  unsigned s;
  int i;
#ifdef RECORDS_REPEAT
  /* bench/run.py's bench-sized build: RECORDS_REPEAT repetitions. */
  for (long rep = 0; rep < RECORDS_REPEAT; rep++) {
#endif
  for (i = 0; i < 6; i++) {
    recs[i].key = 0x9e3779b9u * (unsigned)(i + 1);
    recs[i].val = 0x85ebca6bu ^ (unsigned)i;
  }
  s = checksum(recs, 6);
  for (i = 28; i >= 0; i -= 4)
    putchar(hex[(s >> i) & 15u]);
  putchar('\n');
#ifdef RECORDS_REPEAT
  }
#endif
  return 0;
}
