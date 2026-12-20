/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* The GCC side of the s3-22int-double ABI test (`abi.py s3`), compiled
   by gcc -O0: g22 takes 22 INTEGER arguments (six in registers, sixteen
   on the stack) and a double (in %xmm0); v is a variadic function with a
   named double and 22 INTEGER trailing arguments, read with va_arg,
   entered through al.S's v_al, which records the caller's %al in
   v_al_seen; c22 calls the caller's h22, of the same type as g22; g68
   takes six INTEGER and eight SSE arguments (every argument register of
   both classes), and c68 calls the caller's h68, of g68's type. */
#include <stdarg.h>

unsigned char v_al_seen;

double g22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6 + a7 * 7 + a8 * 8 + a9 * 9 + a10 * 10 + a11 * 11 + a12 * 12 + a13 * 13 + a14 * 14 + a15 * 15 + a16 * 16 + a17 * 17 + a18 * 18 + a19 * 19 + a20 * 20 + a21 * 21 + a22 * 22) + d;
}

int v(double d, ...) {
  va_list ap;
  va_start(ap, d);
  long s = 0;
  for (int i = 1; i <= 22; i++) s += va_arg(ap, int) * i;
  va_end(ap);
  return (int)s + (int)(d * 4.0);
}

double h22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d);

double c22(void) {
  return h22(1001, 1002, 1003, 1004, 1005, 1006, 1007, 1008, 1009, 1010, 1011, 1012, 1013, 1014, 1015, 1016, 1017, 1018, 1019, 1020, 1021, 1022, 0.75);
}

double g68(long a1, long a2, long a3, long a4, long a5, long a6, double d1, double d2, double d3, double d4, double d5, double d6, double d7, double d8) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6) + d1 * 100.0 + d2 * 200.0 + d3 * 300.0 + d4 * 400.0 + d5 * 500.0 + d6 * 600.0 + d7 * 700.0 + d8 * 800.0;
}

double h68(long a1, long a2, long a3, long a4, long a5, long a6, double d1, double d2, double d3, double d4, double d5, double d6, double d7, double d8);

double c68(void) {
  return h68(21, 22, 23, 24, 25, 26, 0.25, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.0);
}
