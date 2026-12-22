/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/crc32.c: the CRC-32 of IEEE 802.3 (reflected
 * polynomial 0xedb88320), table-driven (software tracker,
 * docs/TRACKER.md). Two rows build it: crc32, as it is, and crc32-g3,
 * with -g3, which asks GCC for macro information for a debugger.
 *
 * The hardening-debug demo: built as crc32-g3, its only obstacle is the
 * -g3 option (level 3 debug information: -g itself is accepted since
 * milestone 11's D1b3a), so it needs no other unblocker. It prints with
 * putchar.
 */
#include <stdio.h>

static unsigned table[256];
static const char check[] = "123456789";
static const char hex[] = "0123456789abcdef";

static void make_table(void) {
  unsigned i, k, c;
  for (i = 0; i < 256; i++) {
    c = i;
    for (k = 0; k < 8; k++)
      c = c & 1u ? 0xedb88320u ^ (c >> 1) : c >> 1;
    table[i] = c;
  }
}

static unsigned crc32(const unsigned char *p, unsigned long n) {
  unsigned c = 0xffffffffu;
  unsigned long i;
  for (i = 0; i < n; i++)
    c = table[(c ^ p[i]) & 0xffu] ^ (c >> 8);
  return c ^ 0xffffffffu;
}

static void print_hex(unsigned v) {
  int k;
  for (k = 28; k >= 0; k -= 4)
    putchar(hex[(v >> k) & 15u]);
  putchar('\n');
}

/* bench/run.py's bench-sized build sets CRC32_BYTES (docs/BENCHMARKS.md,
   *Classics*); without it, this is the tracker's program. */
#ifndef CRC32_BYTES
#define CRC32_BYTES 65536
#endif
static unsigned char buf[CRC32_BYTES];

int main(void) {
  unsigned long i;
  make_table();
  /* The standard check value: CRC-32 of "123456789" is cbf43926. */
  print_hex(crc32((const unsigned char *)check, 9));
  for (i = 0; i < sizeof buf; i++)
    buf[i] = (unsigned char)(i * 7 + (i >> 8));
  print_hex(crc32(buf, sizeof buf));
  return 0;
}
