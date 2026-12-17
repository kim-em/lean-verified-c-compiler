/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/ticks.c: a polled device simulated in memory,
 * with its status and data registers volatile, as memory-mapped
 * registers are (software tracker, docs/TRACKER.md).
 *
 * The volatile demo: its only construct outside lean-cc's intake is the
 * volatile qualifier. No string literal is used and no variadic function
 * is called.
 */
#include <stdio.h>

#define BYTES 64

/* The device: status bit 0 set means a byte is ready in data. Here the
   program plays both sides, so every access to them is a volatile access
   (C17 6.7.3p7) that the compiler must perform, in order. */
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
  unsigned sum = 0, x = 7;
  int i;
  for (i = 0; i < BYTES; i++) {
    x = (x * 75u + 74u) % 65537u;
    device_put((unsigned char)x);
    sum = sum * 33u + driver_get();
  }
  /* The checksum in hexadecimal. */
  for (i = 28; i >= 0; i -= 4) {
    int d = (int)((sum >> i) & 15u);
    putchar(d < 10 ? '0' + d : 'a' + (d - 10));
  }
  putchar('\n');
  return 0;
}
