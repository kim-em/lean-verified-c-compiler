/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   tests/abi/narrow/narrow.c: the unit under test of the narrow-integer
   ABI test (docs/TESTING.md, *ABI interop*), compiled by the compiler
   under test. Its functions take and return the integer types narrower
   than 64 bits; probe.c calls them with garbage in every register bit
   above each argument's width, and they call dirty.S's functions, which
   return results with garbage above the result's width. The psABI leaves
   those bits unspecified (only _Bool's bits 1-7 are fixed), so neither
   side may rely on them. n_out calls ext.S's functions, which check that
   this unit extends its narrow arguments to 32 bits, as GCC and Clang
   callees may expect. */


signed char d_sc(void);
unsigned char d_uc(void);
char d_c(void);
short d_s(void);
unsigned short d_us(void);
unsigned d_u(void);
int d_i(void);
int x_ext(signed char a, unsigned char b, short c, unsigned short d, char e, unsigned f);
int x_ext2(unsigned char a, signed char b, unsigned short c, short d);
int x_extb(_Bool a, _Bool b, _Bool c);
_Bool d_b(void);
_Bool d_b0(void);

/* Every argument widened to 64 bits in the callee. */
long n_wide(signed char a, unsigned char b, short c, unsigned short d, char e, unsigned f) {
  long x = a;
  long y = b;
  long z = c;
  long w = d;
  long v = e;
  long u = f;
  return ((((x * 1000 + y) * 100000 + z) ^ (w << 20)) + v * 7) ^ (u << 13);
}

/* Narrow arguments combined in int arithmetic. */
int n_mix(unsigned short a, signed char b, unsigned char c, short d, int e, unsigned f) {
  return a * 3 + b * 5 + c * 7 + d * 11 + (e >> 4) + (int)(f >> 8);
}

/* Pointer arithmetic with a narrow index taken as an argument. */
int n_tab[300];
int n_index(unsigned char i, signed char j, short k, unsigned short l) {
  int *p = n_tab + 150;
  return *(p + j) + *(n_tab + i) + *(p + k) + *(n_tab + l);
}

signed char n_ret_sc(int v) { return v; }
unsigned char n_ret_uc(int v) { return v; }
char n_ret_c(long v) { return v; }
short n_ret_s(unsigned v) { return v; }
unsigned short n_ret_us(long v) { return v; }
unsigned n_ret_u(long v) { return v; }
_Bool n_ret_b(long v) { return v; }

/* The results of dirty.S's functions, declared with their narrow types
   (d_sc and so on are the same code, under names declared narrow), each
   widened to 64 bits: 0 if each is the narrow value, else the number of
   the first wrong one. */
int n_calls(void) {
  long t;
  t = d_sc();
  if (t != -128) { return 1; }
  t = d_uc();
  if (t != 200) { return 2; }
  t = d_c();
  if (t != -3) { return 3; }
  t = d_s();
  if (t != -30000) { return 4; }
  t = d_us();
  if (t != 60000) { return 5; }
  t = d_u();
  if (t != 4000000000) { return 6; }
  t = d_i();
  if (t != -2000000000) { return 7; }
  unsigned long ut = d_uc();
  if (ut != 200) { return 8; }
  ut = d_sc();
  if (ut != 18446744073709551488u) { return 9; }
  t = d_b();
  if (t != 1) { return 10; }
  t = d_b0();
  if (t != 0) { return 11; }
  return 0;
}

/* Narrow arguments to foreign callees (ext.S), which check the low 32 bits
   of each argument register: the values are computed from `k` (0), so
   each is a narrow value of the unit before it is passed. 0 if every
   argument is extended to 32 bits by its type, else the failing
   arguments' mask (x_ext2's shifted by 8, x_extb's by 12: a _Bool
   argument is 0 or 1 in its low 32 bits). */
int n_out(int k) {
  signed char a = k - 5;
  unsigned char b = k + 200;
  short c = k - 30000;
  unsigned short d = k + 60000;
  char e = k - 3;
  unsigned f = k + 4000000000u;
  int r = x_ext(a, b, c, d, e, f);
  unsigned char a2 = k - 1;
  signed char b2 = k - 128;
  unsigned short c2 = k - 1;
  short d2 = k - 1;
  _Bool ba = k + 256;
  _Bool bb = k;
  _Bool bc = k - 1;
  return r | (x_ext2(a2, b2, c2, d2) << 8) | (x_extb(ba, bb, bc) << 12);
}
