/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/wc.c: counts the lines, words and characters
 * of standard input, as wc does (software tracker, docs/TRACKER.md).
 */
#include <stdio.h>

int main(void) {
  long lines = 0, words = 0, chars = 0;
  int c, in_word = 0;
  while ((c = getchar()) != EOF) {
    chars++;
    if (c == '\n')
      lines++;
    /* The C locale's white-space characters (C17 7.4.1.10). */
    if (c == ' ' || c == '\n' || c == '\t' || c == '\v' || c == '\f' || c == '\r') {
      in_word = 0;
    } else if (!in_word) {
      in_word = 1;
      words++;
    }
  }
  printf("%ld %ld %ld\n", lines, words, chars);
  return 0;
}
