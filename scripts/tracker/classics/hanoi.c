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

static unsigned long moves;
static unsigned long check;

static void hanoi(int n, int from, int to, int via) {
  if (n == 0)
    return;
  hanoi(n - 1, from, via, to);
  moves++;
  check = check * 31 + (unsigned long)(from * 3 + to);
  hanoi(n - 1, via, to, from);
}

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  hanoi(discs, 0, 2, 1);
  print_ulong(moves);
  putchar(' ');
  print_ulong(check);
  putchar('\n');
  return 0;
}
