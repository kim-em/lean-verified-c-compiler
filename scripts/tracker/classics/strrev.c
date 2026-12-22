/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/strrev.c: reverses its command-line arguments
 * in place, through pointers (software tracker, docs/TRACKER.md).
 */
#include <stdio.h>
#include <string.h>

static void reverse(char *s) {
  char *e = s + strlen(s);
  while (s < e) {
    char t = *s;
    *s++ = *--e;
    *e = t;
  }
}

int main(int argc, char **argv) {
  int i;
#ifdef STRREV_REPEAT
  /* bench/run.py's bench-sized build: STRREV_REPEAT repetitions. */
  for (long rep = 0; rep < STRREV_REPEAT; rep++) {
#endif
  for (i = 1; i < argc; i++) {
    reverse(argv[i]);
    puts(argv[i]);
  }
#ifdef STRREV_REPEAT
  }
#endif
  return 0;
}
