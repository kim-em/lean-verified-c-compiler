/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/rgb.c: alpha blending of RGB pixels, one
 * function taking both colours' channels and the weight (software
 * tracker, docs/TRACKER.md).
 *
 * The bounds demo until the slice passed stack parameters (#755): a
 * function of seven parameters, the seventh on the stack. It prints with
 * putchar.
 */
#include <stdio.h>

static const char hex[] = "0123456789abcdef";

static unsigned blend(unsigned r1, unsigned g1, unsigned b1, unsigned r2, unsigned g2, unsigned b2,
                      unsigned alpha) {
  unsigned r = (r1 * alpha + r2 * (255u - alpha)) / 255u;
  unsigned g = (g1 * alpha + g2 * (255u - alpha)) / 255u;
  unsigned b = (b1 * alpha + b2 * (255u - alpha)) / 255u;
  return r << 16 | g << 8 | b;
}

static void print_rgb(unsigned v) {
  int i;
  putchar('#');
  for (i = 20; i >= 0; i -= 4)
    putchar(hex[(v >> i) & 15u]);
}

int main(void) {
  unsigned a, sum = 0;
#ifdef RGB_REPEAT
  /* bench/run.py's bench-sized build: RGB_REPEAT repetitions. */
  for (long rep = 0; rep < RGB_REPEAT; rep++) {
#endif
  for (a = 0; a <= 255; a += 51) {
    print_rgb(blend(255, 128, 0, 0, 64, 255, a));
    putchar(a == 255 ? '\n' : ' ');
  }
  for (a = 0; a < 256; a++)
    sum = sum * 33u + blend(a, 255u - a, a / 2u, 17, 34, 51, a);
  print_rgb(sum & 0xffffffu);
  putchar('\n');
#ifdef RGB_REPEAT
  }
#endif
  return 0;
}
