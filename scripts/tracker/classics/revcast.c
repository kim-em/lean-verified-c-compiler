/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/revcast.c: reverses words in place, with the
 * redundant pointer casts older C code often carries, `(char *)s` of a
 * `char *` (software tracker, docs/TRACKER.md).
 *
 * The void-ptr demo: its only construct outside lean-cc's intake is a
 * cast of a pointer to its own type (C17 6.5.4p5), which the
 * slice refuses as an identity pointer cast. It took over from arena.c
 * when #440 PR 3b admitted the conversions between pointers and
 * integers. It prints with putchar.
 */
#include <stdio.h>

static void reverse(char *s, int len) {
  if (len < 2)
    return;
  char *lo = (char *)s;
  char *hi = (char *)s + len - 1;
  while (lo < hi) {
    char t = *lo;
    *lo = *hi;
    *hi = t;
    lo++;
    hi--;
  }
}

static char text[] = "stressed desserts level drawer";

int main(void) {
  int i = 0, start = 0;
  for (;;) {
    if (text[i] == ' ' || text[i] == '\0') {
      reverse(text + start, i - start);
      start = i + 1;
    }
    if (text[i] == '\0')
      break;
    i++;
  }
  for (i = 0; text[i] != '\0'; i++)
    putchar(text[i]);
  putchar('\n');
  return 0;
}
