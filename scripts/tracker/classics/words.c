/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 * Released under the Apache License 2.0; see LICENSE and NOTICE.
 *
 * scripts/tracker/classics/words.c: a checksum of an array of words,
 * each word read through its byte pointer converted back to a word
 * pointer (software tracker, docs/TRACKER.md).
 *
 * A former bounds demo: the conversion of a byte pointer back to a
 * pointer to the word it points to (C17 6.3.2.3p7), which the intake's
 * size check refused until #755 PR 2 (Slice.checkBackCast); records.c
 * replaced it, until #755 PR 3. It prints with putchar.
 */
#include <stdio.h>

static const char hex[] = "0123456789abcdef";

/* The bytes of one word: a character view of it (C17 6.3.2.3p7). */
static const unsigned char *bytes_of(const unsigned *w) { return (const unsigned char *)w; }

/* Each word read back through its character view, the conversion back
   giving a pointer to the word (C17 6.3.2.3p7). */
static unsigned checksum(const unsigned *data, int n) {
  unsigned s = 0;
  int i;
  for (i = 0; i < n; i++) {
    const unsigned char *b = bytes_of(&data[i]);
    const unsigned *w = (const unsigned *)b;
    s = (s << 5 | s >> 27) ^ *w;
  }
  return s;
}

int main(void) {
  unsigned data[8];
  unsigned s;
  int i;
#ifdef WORDS_REPEAT
  /* bench/run.py's bench-sized build: WORDS_REPEAT repetitions. */
  for (long rep = 0; rep < WORDS_REPEAT; rep++) {
#endif
  for (i = 0; i < 8; i++)
    data[i] = 0x9e3779b9u * (unsigned)(i + 1);
  s = checksum(data, 8);
  for (i = 28; i >= 0; i -= 4)
    putchar(hex[(s >> i) & 15u]);
  putchar('\n');
#ifdef WORDS_REPEAT
  }
#endif
  return 0;
}
