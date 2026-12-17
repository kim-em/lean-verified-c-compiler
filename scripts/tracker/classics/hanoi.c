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
/* hanoi() stops at 0 discs; 40 already takes days. Checked as the C
   constant expression the call uses, not with #if, where signed
   and unsigned integers act as intmax_t and uintmax_t (C17 6.10.1p4). */
/* Evaluated once, into an int constant, so the check and the call see the
   same value (an override using __LINE__ expands differently at each use). */
/* The enumerator must equal the value it was given, so a wide override that
   would narrow to int (GNU C may truncate it, C17 6.7.2.2p2) is refused;
   on one line, so __LINE__ is the same throughout. */
enum { discs = (DISCS) }; _Static_assert((DISCS) == discs && discs >= 0 && discs <= 40, "DISCS must be between 0 and 40");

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
