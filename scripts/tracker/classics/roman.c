/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/roman.c: the numbers 1 to 3999 in Roman
 * numerals, with a checksum (software tracker, docs/TRACKER.md).
 *
 * The string-init demo: its only construct outside lean-cc's intake is a
 * char array initialised from a string literal (the numeral letters). No
 * string literal is used as an expression and no variadic function is
 * called, so it does not also need the strings or varargs-calls
 * unblockers.
 */
#include <stdio.h>

/* The letters for 1, 5, 10, 50, 100, 500 and 1000. */
static const char letters[] = "IVXLCDM";

/* Writes the numeral of n (1 to 3999) into out, which has room for 16
   characters (the longest, MMMDCCCLXXXVIII, has 15), and returns its
   length. */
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

static void print_uint(unsigned v) {
  if (v >= 10)
    print_uint(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  char buf[16];
  unsigned sum = 0;
  int n, i, len;
  for (n = 1; n < 4000; n++) {
    len = roman(n, buf);
    for (i = 0; i < len; i++) {
      sum = sum * 31u + (unsigned char)buf[i];
      if (n <= 50 || n % 500 == 0 || n == 3999)
        putchar(buf[i]);
    }
    if (n <= 50 || n % 500 == 0 || n == 3999)
      putchar('\n');
  }
  print_uint(sum);
  putchar('\n');
  return 0;
}
