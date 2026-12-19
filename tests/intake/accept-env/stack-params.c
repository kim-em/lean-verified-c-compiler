/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   The foreign component of accept/stack-params.c (original work,
   Apache-2.0): gcc-compiled code calling lean-cc's function with stack
   parameters (calls in), up to all 22 of many22's. */
long mix14(int a, int b, int c, int d, int e, int f, signed char g, unsigned short h, int i, long j,
           unsigned char k, short l, unsigned m, long *p);
unsigned long many22(unsigned long a0, unsigned long a1, unsigned long a2, unsigned long a3,
                     unsigned long a4, unsigned long a5, unsigned long a6, unsigned long a7,
                     unsigned long a8, unsigned long a9, unsigned long a10, unsigned long a11,
                     unsigned long a12, unsigned long a13, unsigned long a14, unsigned long a15,
                     unsigned long a16, unsigned long a17, unsigned long a18, unsigned long a19,
                     unsigned long a20, unsigned long a21);

long env_drive(long seed) {
  long y = seed * 7, z = -seed;
  long r = mix14(9, 8, 7, 6, 5, 4, -128, 1, 2, seed, 200, 300, 5u, &y);
  r = r * 31 + mix14(1, 1, 1, 1, 1, 1, 127, 2, -3, -seed, 0, -1, 0xffffffffu, &z);
  /* All 22 slots: parameter k + 1 (k < 21) is 1, so it alone sets bit k
     of many22's result (a zero there clears it), and the last one
     (shifted by 21) is the seed's, deciding the result's top bits. */
  return r ^ (long)many22(1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, (unsigned long)seed << 40);
}
