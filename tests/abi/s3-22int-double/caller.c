/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* The s3-22int-double ABI test's caller (`abi.py s3`), compiled by the
   compiler under test: a call of the GCC-compiled g22 with 22 INTEGER
   arguments and a double (check 1), a call of the GCC-compiled variadic
   v with a named double and 22 INTEGER trailing arguments (check 2), and
   h22, of g22's type, defined here and called from the GCC-compiled c22
   (check 3). Each value is compared with its fold; the status is the
   number of the first failing check, 0 if none fails. */
double g22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d);
int v(double d, ...);
double c22(void);

double h22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6 + a7 * 7 + a8 * 8 + a9 * 9 + a10 * 10 + a11 * 11 + a12 * 12 + a13 * 13 + a14 * 14 + a15 * 15 + a16 * 16 + a17 * 17 + a18 * 18 + a19 * 19 + a20 * 20 + a21 * 21 + a22 * 22) + d;
}

int main(void) {
  if (g22(101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 0.5) != 29095.5) return 1;
  if (v(2.5, -47, -44, -41, -38, -35, -32, -29, -26, -23, -20, -17, -14, -11, -8, -5, -2, 1, 4, 7, 10, 13, 16) != -1255) return 2;
  if (c22() != 256795.75) return 3;
  return 0;
}
