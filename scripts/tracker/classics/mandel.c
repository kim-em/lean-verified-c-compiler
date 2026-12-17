/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/mandel.c: the Mandelbrot set as text, in
 * double arithmetic, printed with putchar (software tracker,
 * docs/TRACKER.md).
 *
 * The floats demo: its only construct outside lean-cc's intake is the
 * floating type double. No string literal is used and no variadic
 * function is called. Every value is computed with + - * and compared
 * with <, all correctly rounded under IEEE 754 (C17 Annex F), so the
 * picture is the same at every optimisation level.
 */
#include <stdio.h>

#define WIDTH 78
#define HEIGHT 32
#define MAX_ITER 200

/* The number of iterations, up to MAX_ITER, before z = z*z + c leaves
   the disc of radius 2. */
static int escape(double cr, double ci) {
  double zr = 0.0, zi = 0.0;
  int k;
  for (k = 0; k < MAX_ITER; k++) {
    double zr2 = zr * zr, zi2 = zi * zi;
    if (zr2 + zi2 > 4.0)
      break;
    zi = 2.0 * zr * zi + ci;
    zr = zr2 - zi2 + cr;
  }
  return k;
}

int main(void) {
  /* From the fewest iterations to the set itself. */
  char shades[] = {' ', '.', ':', '-', '=', '+', '*', '%', '#', '@'};
  int x, y;
  for (y = 0; y < HEIGHT; y++) {
    double ci = -1.2 + 2.4 * y / (HEIGHT - 1);
    for (x = 0; x < WIDTH; x++) {
      double cr = -2.1 + 2.7 * x / (WIDTH - 1);
      int k = escape(cr, ci);
      putchar(shades[k >= MAX_ITER ? 9 : k * 9 / MAX_ITER]);
    }
    putchar('\n');
  }
  return 0;
}
