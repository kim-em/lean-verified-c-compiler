/* SPDX-License-Identifier: Apache-2.0
 * Copyright (c) 2026 Lean FRO, LLC.
 *
 * scripts/tracker/classics/mandel.c: the Mandelbrot set as text, to 200
 * iterations, in double arithmetic, printed with putchar (software
 * tracker, docs/TRACKER.md).
 *
 * The floats demo: its only constructs outside lean-cc's intake are
 * floating ones (the type double, its constants and its operations,
 * comparisons included). No string literal is used and no variadic
 * function is called. Until the intake's refusal of a floating
 * comparison names its type (it names none today), the tracker also
 * shows aggregates for it (docs/TRACKER.md, Unblockers).
 *
 * The coordinates and the recurrence are computed in double with + - * /,
 * and the escape test is zr2 + zi2 > 4.0. The picture is the same at
 * every optimisation level and with every compiler that evaluates as
 * docs/PROFILE.md's floating-point dialect does:
 * double is IEEE binary64, evaluated at its own precision
 * (FLT_EVAL_METHOD 0, C17 5.2.4.2.2p9), rounded to nearest, ties to even,
 * with no contraction of a multiply and an add into one fused operation
 * (FP_CONTRACT off, C17 6.5p8), and the decimal constants converted to
 * the nearest binary64 value (C17 6.4.4.2p3 allows the nearest or either
 * representable value adjacent to it; GCC and Clang take the nearest).
 * gcc and clang on x86-64 evaluate in SSE2 at -std=gnu17 unless told
 * otherwise (GCC's -mfpmath=387 gives FLT_EVAL_METHOD 2), and contract
 * only when FMA instructions are enabled, which the tracker's builds (no
 * -march) do not do unless the compiler was configured with a default
 * -march that has them.
 */
#include <stdio.h>

#define WIDTH 78
#define HEIGHT 32
#define MAX_ITER 200

/* For z = z*z + c from z0 = 0, the first k below MAX_ITER with |zk|^2
   above 4, or MAX_ITER when none of z0 to z(MAX_ITER - 1) is: such a
   point is shown as in the set, which some are not. */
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
  /* From the fewest iterations to MAX_ITER. */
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
