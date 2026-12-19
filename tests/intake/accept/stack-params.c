/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   In the first slice (original work, Apache-2.0): functions with more
   than six parameters, the seventh and later passed on the stack (psABI 3.2.3,
   Bounds.maxParams, at most 22). Stack parameters of every integer width
   and of pointer type, signed and unsigned, read at their own width;
   calls of the unit's own functions (static and external), and calls in
   from gcc-compiled code (accept-env/stack-params.c), up to the 22nd
   parameter. Prints with
   putchar. */
int putchar(int c);
long env_drive(long seed);

static void put_hex(unsigned long v) {
  int i;
  for (i = 60; i >= 0; i -= 4) putchar("0123456789abcdef"[(v >> i) & 15u]);
  putchar('\n');
}

/* Fourteen parameters: eight on the stack, of each width. */
long mix14(int a, int b, int c, int d, int e, int f, signed char g, unsigned short h, int i, long j,
           unsigned char k, short l, unsigned m, long *p) {
  return a + 2L * b + 3L * c + 4L * d + 5L * e + 6L * f + 7L * g + 8L * h + 9L * i + 10L * j + 11L * k + 12L * l +
         13L * (long)m + 14L * *p;
}

/* Seven parameters, the seventh changed in the callee (it owns its slot). */
static int seven(int a, int b, int c, int d, int e, int f, int g) {
  g = g * 3 + a;
  return g - b + c - d + e - f;
}

/* 22 parameters, the most a call passes; external, so gcc-compiled code
   calls it too (accept-env/stack-params.c), reaching its last slot. */
unsigned long many22(unsigned long a0, unsigned long a1, unsigned long a2, unsigned long a3,
                     unsigned long a4, unsigned long a5, unsigned long a6, unsigned long a7,
                     unsigned long a8, unsigned long a9, unsigned long a10, unsigned long a11,
                     unsigned long a12, unsigned long a13, unsigned long a14, unsigned long a15,
                     unsigned long a16, unsigned long a17, unsigned long a18, unsigned long a19,
                     unsigned long a20, unsigned long a21) {
  return a0 ^ (a1 << 1) ^ (a2 << 2) ^ (a3 << 3) ^ (a4 << 4) ^ (a5 << 5) ^ (a6 << 6) ^ (a7 << 7) ^ (a8 << 8) ^
         (a9 << 9) ^ (a10 << 10) ^ (a11 << 11) ^ (a12 << 12) ^ (a13 << 13) ^ (a14 << 14) ^ (a15 << 15) ^
         (a16 << 16) ^ (a17 << 17) ^ (a18 << 18) ^ (a19 << 19) ^ (a20 << 20) ^ (a21 << 21);
}

/* A recursive one: its own calls pass stack arguments too. */
static long rec8(long n, long a, long b, long c, long d, long e, long f, long g) {
  if (n == 0) return a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g;
  return rec8(n - 1, g, a, b, c, d, e, f + n);
}

int main(void) {
  long x = -5;
  put_hex((unsigned long)mix14(1, -2, 3, -4, 5, -6, -7, 65535, -9, -1000000000000L, 255, -32768, 4000000000u, &x));
  put_hex((unsigned long)seven(1, 2, 3, 4, 5, 6, 7));
  put_hex(many22(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 0xffffffffffffffffUL));
  put_hex((unsigned long)rec8(10, 1, 2, 3, 4, 5, 6, 7));
  put_hex((unsigned long)env_drive(3));
  return 0;
}
