/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * scripts/tracker/classics/words.c: a checksum of an array of words
 * walked by a byte cursor, each word read through the cursor converted
 * back to a word pointer (software tracker, docs/TRACKER.md).
 *
 * The bounds demo: its only construct outside lean-cc's intake is the
 * conversion of a byte pointer back to a pointer to the word it points
 * to (C17 6.3.2.3p7), a larger pointee than the intake's size check
 * admits from a pointer other than void * (bounds, Slice.checkBackCast),
 * so it needs no other unblocker. It prints with putchar.
 */
#include <stdio.h>

static const char hex[] = "0123456789abcdef";

static unsigned checksum(const unsigned char *cur, int n) {
  unsigned s = 0;
  int i;
  for (i = 0; i < n; i++) {
    const unsigned *w = (const unsigned *)cur;
    s = (s << 5 | s >> 27) ^ *w;
    cur += sizeof(unsigned);
  }
  return s;
}

int main(void) {
  unsigned data[8];
  unsigned s;
  int i;
  for (i = 0; i < 8; i++)
    data[i] = 0x9e3779b9u * (unsigned)(i + 1);
  s = checksum((const unsigned char *)data, 8);
  for (i = 28; i >= 0; i -= 4)
    putchar(hex[(s >> i) & 15u]);
  putchar('\n');
  return 0;
}
