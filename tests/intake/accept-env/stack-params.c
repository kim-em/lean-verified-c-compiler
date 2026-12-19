/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   The foreign component of accept/stack-params.c (original work,
   Apache-2.0): gcc-compiled code calling lean-cc's function with stack
   parameters (calls in). */
long mix14(int a, int b, int c, int d, int e, int f, signed char g, unsigned short h, int i, long j,
           unsigned char k, short l, unsigned m, long *p);

long env_drive(long seed) {
  long y = seed * 7, z = -seed;
  long r = mix14(9, 8, 7, 6, 5, 4, -128, 1, 2, seed, 200, 300, 5u, &y);
  return r * 31 + mix14(1, 1, 1, 1, 1, 1, 127, 2, -3, -seed, 0, -1, 0xffffffffu, &z);
}
