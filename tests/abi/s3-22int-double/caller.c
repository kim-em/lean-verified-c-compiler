/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* The s3-22int-double ABI test's caller (`abi.py s3`), compiled by the
   compiler under test: a call of the GCC-compiled g22 with 22 INTEGER
   arguments and a double (check 1), a call of the GCC-compiled variadic
   v, through al.S's v_al, with a named double and 22 INTEGER trailing
   arguments (check 2), h22, of g22's type, defined here and called from
   the GCC-compiled c22 (check 3), the same-unit static s22, of g22's
   type, called here (check 4), a call of the GCC-compiled g68 with six
   INTEGER and eight SSE arguments (check 5), and h68, of g68's type,
   defined here and called from the GCC-compiled c68 (check 6), and the
   same-unit static s30 with 22 INTEGER and eight SSE arguments, both
   banks full and sixteen INTEGER ones on the stack (check 8). Each
   value is compared with its fold; check 7 is v's call's %al, which
   must be from 1 (the named double is in %xmm0) to 8 (psABI 3.5.7: an
   upper bound on the vector registers used). The status is the number
   of the first failing check, 0 if none fails. */
double g22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d);
int v_al(double d, ...);
double c22(void);
double g68(long a1, long a2, long a3, long a4, long a5, long a6, double d1, double d2, double d3, double d4, double d5, double d6, double d7, double d8);
double c68(void);
extern unsigned char v_al_seen;

double h22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6 + a7 * 7 + a8 * 8 + a9 * 9 + a10 * 10 + a11 * 11 + a12 * 12 + a13 * 13 + a14 * 14 + a15 * 15 + a16 * 16 + a17 * 17 + a18 * 18 + a19 * 19 + a20 * 20 + a21 * 21 + a22 * 22) + d;
}

static double s22(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6 + a7 * 7 + a8 * 8 + a9 * 9 + a10 * 10 + a11 * 11 + a12 * 12 + a13 * 13 + a14 * 14 + a15 * 15 + a16 * 16 + a17 * 17 + a18 * 18 + a19 * 19 + a20 * 20 + a21 * 21 + a22 * 22) + d;
}

double h68(long a1, long a2, long a3, long a4, long a5, long a6, double d1, double d2, double d3, double d4, double d5, double d6, double d7, double d8) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6) + d1 * 100.0 + d2 * 200.0 + d3 * 300.0 + d4 * 400.0 + d5 * 500.0 + d6 * 600.0 + d7 * 700.0 + d8 * 800.0;
}

static double s30(long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9, long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18, long a19, long a20, long a21, long a22, double d1, double d2, double d3, double d4, double d5, double d6, double d7, double d8) {
  return (double)(a1 * 1 + a2 * 2 + a3 * 3 + a4 * 4 + a5 * 5 + a6 * 6 + a7 * 7 + a8 * 8 + a9 * 9 + a10 * 10 + a11 * 11 + a12 * 12 + a13 * 13 + a14 * 14 + a15 * 15 + a16 * 16 + a17 * 17 + a18 * 18 + a19 * 19 + a20 * 20 + a21 * 21 + a22 * 22) + d1 * 100.0 + d2 * 200.0 + d3 * 300.0 + d4 * 400.0 + d5 * 500.0 + d6 * 600.0 + d7 * 700.0 + d8 * 800.0;
}

int main(void) {
  if (g22(101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 0.5) != 29095.5) return 1;
  v_al_seen = 0xff;
  if (v_al(2.5, -47, -44, -41, -38, -35, -32, -29, -26, -23, -20, -17, -14, -11, -8, -5, -2, 1, 4, 7, 10, 13, 16) != -1255) return 2;
  if (c22() != 256795.75) return 3;
  if (s22(2001, 2002, 2003, 2004, 2005, 2006, 2007, 2008, 2009, 2010, 2011, 2012, 2013, 2014, 2015, 2016, 2017, 2018, 2019, 2020, 2021, 2022, 0.25) != 509795.25) return 4;
  if (g68(11, -12, 13, -14, 15, -16, 0.5, 1.25, -2.5, 3.75, 4.0, -5.5, 6.25, 7.125) != 9774.0) return 5;
  if (c68() != 5611.0) return 6;
  if (v_al_seen < 1 || v_al_seen > 8) return 7;
  if (s30(3001, 3002, 3003, 3004, 3005, 3006, 3007, 3008, 3009, 3010, 3011, 3012, 3013, 3014, 3015, 3016, 3017, 3018, 3019, 3020, 3021, 3022,
          0.5, -1.25, 2.5, -3.75, 4.0, 5.5, -6.25, 7.125) != 768470.0) return 8;
  return 0;
}
