/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/roman.c: the numbers 1 to 3999 in Roman
 * numerals, with a checksum (software tracker, docs/TRACKER.md).
 *
 * A char array initialised from a string literal (the numeral letters,
 * C17 6.7.9p14), which lean-cc's intake now takes; it was the string-init
 * demo until then. Its one string literal is used solely to initialise
 * the array, and no variadic function is called.
 *
 * It prints 1 to 50, every multiple of 500 and 3999, then a checksum of
 * all 3999 numerals: their letters' character codes, so its value is the
 * one for the ASCII codes of I V X L C D M, which those letters have with
 * gcc, clang and lean-cc on x86-64 Linux (C17 5.2.1 leaves the codes to
 * the implementation).
 */
#include <stdio.h>

/* The letters for 1, 5, 10, 50, 100, 500 and 1000. */
static const char letters[] = "IVXLCDM";

/* Writes the numeral of n (1 to 3999) into out, which has room for 16
   characters (the longest, MMMDCCCLXXXVIII, has 15), and returns its
   length. The thousands digit is at most 3, so only letters[6] is read
   for it. */
static int roman(int n, char *out) {
  int len = 0, place = 6, unit = 1000;
  while (unit > 0) {
    int d = n / unit;
    n %= unit;
    if (d == 9) {
      out[len++] = letters[place];
      out[len++] = letters[place + 2];
    } else if (d == 4) {
      out[len++] = letters[place];
      out[len++] = letters[place + 1];
    } else {
      if (d >= 5) {
        out[len++] = letters[place + 1];
        d -= 5;
      }
      while (d-- > 0)
        out[len++] = letters[place];
    }
    unit /= 10;
    place -= 2;
  }
  return len;
}

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  char buf[16];
  /* Reduced modulo 2^32 explicitly: unsigned long may be wider. */
  unsigned long sum = 0;
  int n, i, len, shown;
#ifdef ROMAN_REPEAT
  /* bench/run.py's bench-sized build: ROMAN_REPEAT repetitions. */
  for (long rep = 0; rep < ROMAN_REPEAT; rep++) {
#endif
  for (n = 1; n < 4000; n++) {
    len = roman(n, buf);
    shown = n <= 50 || n % 500 == 0 || n == 3999;
    for (i = 0; i < len; i++) {
      sum = (sum * 31u + (unsigned char)buf[i]) & 0xffffffffUL;
      if (shown)
        putchar(buf[i]);
    }
    if (shown)
      putchar('\n');
  }
#ifdef ROMAN_REPEAT
  }
#endif
  print_ulong(sum);
  putchar('\n');
  return 0;
}
