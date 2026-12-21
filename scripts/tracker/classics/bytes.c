/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/bytes.c: an FNV-1a hash of integers taken byte
 * by byte through an unsigned char pointer, as a hash table's key
 * function does (software tracker, docs/TRACKER.md).
 *
 * The provenance demo until #361 P1: its only construct outside lean-cc's
 * intake was a type-changing pointer conversion used inline for an
 * access, ((const unsigned char *)&key)[i] (C17 6.3.2.3p7, 6.5p7;
 * slice.pun), a byte view of an integer variable, which the intake takes
 * since (Slice.varView); bytetype.c took over. It prints with putchar,
 * and its hashes assume x86-64's little-endian layout.
 */
#include <stdio.h>

static unsigned fnv1a(unsigned long key) {
  unsigned h = 2166136261u;
  int i;
  for (i = 0; i < 8; i++) {
    h ^= ((const unsigned char *)&key)[i];
    h *= 16777619u;
  }
  return h;
}

static const char hex[] = "0123456789abcdef";

static void print_hex(unsigned v) {
  int k;
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(v >> k) & 15u]);
}

int main(void) {
  unsigned acc = 0;
  unsigned long k;
  for (k = 0; k < 8; k++) {
    print_hex(fnv1a(k));
    putchar(k == 7 ? '\n' : ' ');
  }
  for (k = 0; k < 200000; k++)
    acc ^= fnv1a(k * 2654435761UL);
  print_hex(acc);
  putchar('\n');
  return 0;
}
