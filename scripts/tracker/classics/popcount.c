/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/popcount.c: population counts by a byte
 * table, built with -fvisibility=protected as code meant for a shared
 * library is (software tracker, docs/TRACKER.md).
 *
 * The pic demo: its only obstacle is the -fvisibility=protected option
 * (a symbol visibility other than default or hidden, which lean-cc
 * honours since #469; milestone 6), so it needs no other unblocker. It
 * prints with putchar.
 */
#include <stdio.h>

static unsigned char bits[256];

unsigned popcount64(unsigned long v) {
  unsigned n = 0;
  int i;
  for (i = 0; i < 8; i++)
    n += bits[(v >> (8 * i)) & 0xffu];
  return n;
}

static void print_ulong(unsigned long v) {
  if (v >= 10)
    print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  unsigned long v, total = 0;
  int i;
  for (i = 1; i < 256; i++)
    bits[i] = (unsigned char)(bits[i / 2] + (i & 1));
  for (v = 0; v < 1000000; v++)
    total += popcount64(v * 0x9e3779b97f4a7c15UL);
  print_ulong(total);
  putchar('\n');
  return 0;
}
