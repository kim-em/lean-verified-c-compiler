/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/packages/crypto/rot-13-driver.c: the software
 * tracker's driver for Brad Conte's crypto-algorithms ROT-13
 * (docs/TRACKER.md, Packages). Written from the library's header
 * (rot-13.h), not from its code; nothing was copied from it.
 *
 * It applies ROT-13 to the letters of the alphabet in both cases and a
 * few other characters, prints the result, applies it again, prints that,
 * and exits 1 unless the first result is the alphabet rotated by 13 (and
 * the other characters unchanged) and the second the original. It prints
 * with putchar only (no string literal and no variadic call, so the
 * driver itself is inside lean-cc's intake).
 */
#include <stdio.h>
#include "rot-13.h"

#define N 56

static char text[N + 1];

static void put_text(void) {
  int i;
  for (i = 0; i < N; i++)
    putchar(text[i]);
  putchar('\n');
}

/* The I-th character of the input: the 26 lower-case letters, the 26
   upper-case ones, then a space, '0', '!' and '~'. C17 5.2.1 does not
   make the letters contiguous, so each is spelled out. */
static const char lower[26] = {'a', 'b', 'c', 'd', 'e', 'f', 'g', 'h', 'i', 'j', 'k', 'l', 'm',
                               'n', 'o', 'p', 'q', 'r', 's', 't', 'u', 'v', 'w', 'x', 'y', 'z'};
static const char upper[26] = {'A', 'B', 'C', 'D', 'E', 'F', 'G', 'H', 'I', 'J', 'K', 'L', 'M',
                               'N', 'O', 'P', 'Q', 'R', 'S', 'T', 'U', 'V', 'W', 'X', 'Y', 'Z'};
static const char other[4] = {' ', '0', '!', '~'};

static char input(int i) {
  return i < 26 ? lower[i] : i < 52 ? upper[i - 26] : other[i - 52];
}

static char rotated(int i) {
  return i < 26 ? lower[(i + 13) % 26] : i < 52 ? upper[(i - 26 + 13) % 26] : other[i - 52];
}

int main(void) {
  int i, failed = 0;
  for (i = 0; i < N; i++)
    text[i] = input(i);
  text[N] = 0;
  rot13(text);
  put_text();
  for (i = 0; i < N; i++)
    if (text[i] != rotated(i))
      failed = 1;
  rot13(text);
  put_text();
  for (i = 0; i < N; i++)
    if (text[i] != input(i))
      failed = 1;
  return failed;
}
