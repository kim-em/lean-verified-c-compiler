/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/hanoi.c: the towers of Hanoi, counting moves
 * and printing a checksum with putchar (software tracker,
 * docs/TRACKER.md).
 */
#include <stdio.h>

/* The number of discs; the tracker sets it (programs.toml) so that a run
   lasts long enough to time. */
#ifndef DISCS
#define DISCS 20
#endif
/* hanoi() stops at 0 discs, and 40 already takes days.
   The override is checked as a C constant expression in its own (possibly
   wider) type, before it becomes the int enumerator the program uses: not
   with #if, where signed and unsigned integers act as intmax_t and
   uintmax_t (C17 6.10.1p4), and not after the enumerator's conversion,
   which GNU C may narrow (C17 6.7.2.2p2). IN_RANGE's argument is
   macro-replaced once, before substitution (C17 6.10.3.1), so every use
   of X sees the same tokens, even for __LINE__ or __COUNTER__. The result
   is an int (the cast is of a value in range), so the sentinel -1 is not
   converted to an unsigned type (C17 6.5.15p5). `(x) & 0` makes a
   floating override (1.75) a constraint violation (C17 6.5.10p2), rather
   than one GNU C folds and truncates. */
#define IN_RANGE(x, lo, hi) (((x) & 0) == 0 && (x) >= (lo) && (x) <= (hi) ? (int)(x) : -1)
enum { discs = IN_RANGE(DISCS, 0, 40) };
_Static_assert(discs >= 0, "DISCS must be between 0 and 40");

/* At least 64 bits (C17 5.2.4.2.1): 2^40 - 1 moves fit, whatever the
   width of unsigned long. */
static unsigned long long moves;
static unsigned long long check;

static void hanoi(int n, int from, int to, int via) {
  if (n == 0)
    return;
  hanoi(n - 1, from, via, to);
  moves++;
  /* Modulo 2^64 on every target: unsigned long long has at least 64
     value bits (C17 5.2.4.2.1), maybe more, and its arithmetic wraps
     modulo a power of two that 2^64 divides (C17 6.2.5p9). */
  check = (check * 31 + (unsigned long long)(from * 3 + to)) & 0xffffffffffffffffULL;
  hanoi(n - 1, via, to, from);
}

static void print_ull(unsigned long long v) {
  if (v >= 10)
    print_ull(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  hanoi(discs, 0, 2, 1);
  print_ull(moves);
  putchar(' ');
  print_ull(check);
  putchar('\n');
  return 0;
}
