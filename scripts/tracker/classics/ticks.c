/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/ticks.c: a polled device simulated in memory,
 * with its status and data registers volatile, as memory-mapped
 * registers are (software tracker, docs/TRACKER.md).
 *
 * The volatile demo until c-2c admitted volatile objects of static
 * storage duration with their reads and stores, which lean-cc compiles
 * since (vcount.c, a volatile read-modify-write, is the demo now). No
 * string literal is used and no variadic function is called.
 *
 * It prints a checksum of the 64 bytes passed, in hexadecimal.
 */
#include <stdio.h>

#define BYTES 64

/* The device: status bit 0 set means a byte is ready in data. Here the
   program plays both sides. Each read and write of them is one volatile
   access (what an access is, C17 6.7.3 leaves to the implementation, in
   paragraph 7 as N1570 and docs/PROFILE.md number it, 8 in N2176:
   docs/PROFILE.md, Volatile), and the compiler must perform them in
   order: each is in its own full expression (C17 6.8p4), and volatile
   accesses are observable behaviour (C17 5.1.2.3p6). */
static volatile unsigned char status;
static volatile unsigned char data;

static void device_put(unsigned char b) {
  data = b;
  status = 1;
}

static unsigned char driver_get(void) {
  unsigned char b;
  while ((status & 1) == 0)
    ;
  b = data;
  status = 0;
  return b;
}

int main(void) {
  /* Each digit's character, without a string literal: C17 5.2.1 makes
     only '0' to '9' consecutive. */
  char hex[] = {'0', '1', '2', '3', '4', '5', '6', '7',
                '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'};
  /* unsigned long has at least 32 bits (C17 5.2.4.2.1): x * 75 stays
     below 2^23, and the checksum is reduced modulo 2^32 explicitly. */
  unsigned long sum = 0, x = 7;
  int i;
  for (i = 0; i < BYTES; i++) {
    x = (x * 75ul + 74ul) % 65537ul;
    /* The low eight bits, whatever CHAR_BIT is. */
    device_put((unsigned char)(x & 0xfful));
    sum = (sum * 33ul + driver_get()) & 0xfffffffful;
  }
  for (i = 28; i >= 0; i -= 4)
    putchar(hex[(sum >> i) & 15ul]);
  putchar('\n');
  return 0;
}
