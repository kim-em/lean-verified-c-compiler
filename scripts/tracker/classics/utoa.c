/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/utoa.c: the factorials up to 12!, each
 * converted to decimal into a block-scope static buffer and printed
 * (software tracker, docs/TRACKER.md).
 *
 * The names demo: its only construct outside lean-cc's intake is a
 * block-scope static object (C17 6.2.4p3) whose identifier is `str`.
 * The frontend names it `str.N`, whose label `tag.str.N` could be a
 * string literal's (`tag..str.N`) of a unit whose tag is one `.` shorter,
 * so the slice refuses it (Names.blockStatic); renamed to `buf` (or to
 * any other fresh identifier of the block that `Names.nameOk` takes) it
 * compiles. It
 * prints with putchar.
 */
int putchar(int c);

static char *utoa(unsigned v) {
  static char str[12];
  char *p = str + 11;
  *p = 0;
  do {
    p--;
    *p = (char)('0' + v % 10);
    v /= 10;
  } while (v != 0);
  return p;
}

static void print(const char *s) {
  while (*s) {
    putchar(*s);
    s++;
  }
}

int main(void) {
  unsigned i, f = 1;
  for (i = 1; i <= 12; i++) {
    f *= i;
    print(utoa(f));
    putchar('\n');
  }
  return 0;
}
