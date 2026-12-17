/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Black-box check of the complex multiplication and division profile of
   the C semantics (VerifiedCCSpec/C/Complex.lean: cmul, cdivRecover,
   cdiv32, cdiv64; docs/C-SEMANTICS.md, *Complex types*) against the
   compiler that builds this file. Each function below restates the
   profile as the Lean definitions give it; main draws operand
   quadruples (special values, the ends of the range, the boundaries of
   the scaling and of Smith's alternative, random bit patterns and
   random powers of two) and compares the compiler's `*` and `/` with
   the profile, bit for bit, every NaN counting as one value (payloads
   and NaN signs are left to the NaN choice rule). First, the fixed
   quotients of `gcc_boundaries`, `nan_sign_scaled` (the signed zeros a
   NaN part's sign gives), `annexG_f32_overflow` and `mixed_vs_complex`
   are checked against the bits those tests expect, so a short run
   checks them too, and so is `sub_copy_table` (the imaginary part that
   z + x, z - x and x - z copy or negate, bit for bit, NaN payloads
   included). The mixed real/complex operations are checked on the
   random operands as well (a real operand taking part as a real value;
   a copied or negated part bit for bit).

   With --corpus, it prints the compiler's results on the first
   quadruples instead, the corpus the Lean test `gcc_corpus` checks the
   semantics against (print_corpus).

   Run with tests/complex-gcc/run.sh (GCC 12 or later at -O0 on x86-64;
   GCC 11 divides without the scaling). The results are host-compiler
   cross-checks (GCC 14.2 here), not lvcc's reference compiler, the
   pinned GCC 11 of decision 43. Exits non-zero on a mismatch. */
#include <errno.h>
#include <float.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define BIG (DBL_MAX / 2)
#define UP 0x1p52
#define DOWN 0x1p-52
#define BIG_UP (BIG / UP)

/* A volatile round trip keeps each operation rounded on its own. */
static double r64(double x) { volatile double v = x; return v; }
static float r32(float x) { volatile float v = x; return v; }

static double box(double x) { return copysign(isinf(x) ? 1.0 : 0.0, x); }

/* The recovery of C11 G.5.1 Example 2 (cdivRecover), in double. */
static void recover64(double a, double b, double c, double d, double *x, double *y) {
  if (!(isnan(*x) && isnan(*y))) return;
  if (c == 0.0 && d == 0.0 && (!isnan(a) || !isnan(b))) {
    *x = r64(copysign(INFINITY, c) * a); *y = r64(copysign(INFINITY, c) * b);
  } else if ((isinf(a) || isinf(b)) && isfinite(c) && isfinite(d)) {
    a = box(a); b = box(b);
    *x = r64(INFINITY * r64(r64(a * c) + r64(b * d)));
    *y = r64(INFINITY * r64(r64(b * c) - r64(a * d)));
  } else if ((isinf(c) || isinf(d)) && isfinite(a) && isfinite(b)) {
    c = box(c); d = box(d);
    *x = r64(0.0 * r64(r64(a * c) + r64(b * d)));
    *y = r64(0.0 * r64(r64(b * c) - r64(a * d)));
  }
}

static void recover32(float a, float b, float c, float d, float *x, float *y) {
  if (!(isnan(*x) && isnan(*y))) return;
  if (c == 0.0f && d == 0.0f && (!isnan(a) || !isnan(b))) {
    *x = r32(copysignf(INFINITY, c) * a); *y = r32(copysignf(INFINITY, c) * b);
  } else if ((isinf(a) || isinf(b)) && isfinite(c) && isfinite(d)) {
    a = copysignf(isinf(a) ? 1.0f : 0.0f, a); b = copysignf(isinf(b) ? 1.0f : 0.0f, b);
    *x = r32(INFINITY * r32(r32(a * c) + r32(b * d)));
    *y = r32(INFINITY * r32(r32(b * c) - r32(a * d)));
  } else if ((isinf(c) || isinf(d)) && isfinite(a) && isfinite(b)) {
    c = copysignf(isinf(c) ? 1.0f : 0.0f, c); d = copysignf(isinf(d) ? 1.0f : 0.0f, d);
    *x = r32(0.0f * r32(r32(a * c) + r32(b * d)));
    *y = r32(0.0f * r32(r32(b * c) - r32(a * d)));
  }
}

/* cdiv64. The divisor's larger part `e` is |d| when |c| < |d|, else |c|
   (a NaN `c` is the larger part). All four parts are halved when
   e >= BIG; else multiplied by 2^52 when e < 2^-52, or when e < BIG/2^52
   and one dividend part is below DBL_MIN with the other below BIG/2^52.
   Smith's formula follows, with the alternative unless |r| > DBL_MIN. */
static void cdiv64(double a, double b, double c, double d, double *x, double *y) {
  int lt = fabs(c) < fabs(d);
  double e = lt ? fabs(d) : fabs(c);
  int small = e < BIG_UP && ((fabs(a) < DBL_MIN && fabs(b) < BIG_UP) || (fabs(b) < DBL_MIN && fabs(a) < BIG_UP));
  double k = e >= BIG ? 0.5 : (e < DOWN || small) ? UP : 1.0;
  if (k != 1.0) {
    a = isnan(a) ? a : r64(a * k); b = isnan(b) ? b : r64(b * k);
    c = isnan(c) ? c : r64(c * k); d = isnan(d) ? d : r64(d * k);
  }
  if (fabs(c) < fabs(d)) {
    double r = r64(c / d), den = r64(r64(c * r) + d);
    if (fabs(r) > DBL_MIN) {
      *x = r64(r64(r64(a * r) + b) / den); *y = r64(r64(r64(b * r) - a) / den);
    } else {
      *x = r64(r64(r64(c * r64(a / d)) + b) / den); *y = r64(r64(r64(c * r64(b / d)) - a) / den);
    }
  } else {
    double r = r64(d / c), den = r64(r64(d * r) + c);
    if (fabs(r) > DBL_MIN) {
      *x = r64(r64(r64(b * r) + a) / den); *y = r64(r64(b - r64(a * r)) / den);
    } else {
      *x = r64(r64(a + r64(d * r64(b / c))) / den); *y = r64(r64(b - r64(d * r64(a / c))) / den);
    }
  }
  recover64(a, b, c, d, x, y);
}

/* cdiv32: the textbook formula in double, each part rounded to float,
   then the recovery in float on the original parts. */
static void cdiv32(float a, float b, float c, float d, float *x, float *y) {
  double A = a, B = b, C = c, D = d;
  double den = r64(r64(C * C) + r64(D * D));
  *x = (float)r64(r64(r64(A * C) + r64(B * D)) / den);
  *y = (float)r64(r64(r64(B * C) - r64(A * D)) / den);
  recover32(a, b, c, d, x, y);
}

/* cmul, double: the products, then G.5.1 Example 1's recovery. */
static void cmul64(double a, double b, double c, double d, double *x, double *y) {
  double ac = r64(a * c), bd = r64(b * d), ad = r64(a * d), bc = r64(b * c);
  *x = r64(ac - bd); *y = r64(ad + bc);
  if (!(isnan(*x) && isnan(*y))) return;
  int rec = 0;
  if (isinf(a) || isinf(b)) {
    a = copysign(isinf(a) ? 1.0 : 0.0, a); b = copysign(isinf(b) ? 1.0 : 0.0, b);
    if (isnan(c)) c = copysign(0.0, c);
    if (isnan(d)) d = copysign(0.0, d);
    rec = 1;
  }
  if (isinf(c) || isinf(d)) {
    c = copysign(isinf(c) ? 1.0 : 0.0, c); d = copysign(isinf(d) ? 1.0 : 0.0, d);
    if (isnan(a)) a = copysign(0.0, a);
    if (isnan(b)) b = copysign(0.0, b);
    rec = 1;
  }
  if (!rec && (isinf(ac) || isinf(bd) || isinf(ad) || isinf(bc))) {
    if (isnan(a)) a = copysign(0.0, a);
    if (isnan(b)) b = copysign(0.0, b);
    if (isnan(c)) c = copysign(0.0, c);
    if (isnan(d)) d = copysign(0.0, d);
    rec = 1;
  }
  if (rec) {
    *x = r64(INFINITY * r64(r64(a * c) - r64(b * d)));
    *y = r64(INFINITY * r64(r64(a * d) + r64(b * c)));
  }
}

/* cmul, float: the same in float. */
static void cmul32(float a, float b, float c, float d, float *x, float *y) {
  float ac = r32(a * c), bd = r32(b * d), ad = r32(a * d), bc = r32(b * c);
  *x = r32(ac - bd); *y = r32(ad + bc);
  if (!(isnan(*x) && isnan(*y))) return;
  int rec = 0;
  if (isinf(a) || isinf(b)) {
    a = copysignf(isinf(a) ? 1.0f : 0.0f, a); b = copysignf(isinf(b) ? 1.0f : 0.0f, b);
    if (isnan(c)) c = copysignf(0.0f, c);
    if (isnan(d)) d = copysignf(0.0f, d);
    rec = 1;
  }
  if (isinf(c) || isinf(d)) {
    c = copysignf(isinf(c) ? 1.0f : 0.0f, c); d = copysignf(isinf(d) ? 1.0f : 0.0f, d);
    if (isnan(a)) a = copysignf(0.0f, a);
    if (isnan(b)) b = copysignf(0.0f, b);
    rec = 1;
  }
  if (!rec && (isinf(ac) || isinf(bd) || isinf(ad) || isinf(bc))) {
    if (isnan(a)) a = copysignf(0.0f, a);
    if (isnan(b)) b = copysignf(0.0f, b);
    if (isnan(c)) c = copysignf(0.0f, c);
    if (isnan(d)) d = copysignf(0.0f, d);
    rec = 1;
  }
  if (rec) {
    *x = r32(INFINITY * r32(r32(a * c) - r32(b * d)));
    *y = r32(INFINITY * r32(r32(a * d) + r32(b * c)));
  }
}

static int same64(double p, double q) {
  if (isnan(p) && isnan(q)) return 1;
  uint64_t u, v; memcpy(&u, &p, 8); memcpy(&v, &q, 8); return u == v;
}
static int same32(float p, float q) {
  if (isnan(p) && isnan(q)) return 1;
  uint32_t u, v; memcpy(&u, &p, 4); memcpy(&v, &q, 4); return u == v;
}

/* Bit for bit, NaNs included: for a part that is copied or negated, not computed. */
static int raw64(double p, double q) { uint64_t u, v; memcpy(&u, &p, 8); memcpy(&v, &q, 8); return u == v; }
static int raw32(float p, float q) { uint32_t u, v; memcpy(&u, &p, 4); memcpy(&v, &q, 4); return u == v; }

static uint64_t st = 88172645463325252ull;
static uint64_t rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }

static double pick(void) {
  static const double sp[] = {0.0, -0.0, 1.0, -1.0, 3.0, DBL_MIN, -DBL_MIN, DBL_MAX, -DBL_MAX,
    DBL_TRUE_MIN, DBL_EPSILON, 0x1p-1, 0x1.0000000000001p-2, BIG, BIG_UP, DOWN, UP, INFINITY,
    -INFINITY, NAN, 0x1p-1023, 0x1.fffffffffffffp-1023, 0x1p-970, 0x1p+970, 0x1.fffffffffffffp+1022};
  uint64_t r = rnd();
  switch (r % 4) {
  case 0: return sp[(r >> 8) % (sizeof sp / sizeof sp[0])];
  case 1: { uint64_t u = rnd(); double v; memcpy(&v, &u, 8); return v; }
  case 2: {
    /* One draw per statement: the order of evaluation of the operands of
       one expression is unspecified (C17 6.5p3), and the corpus must not
       depend on the compiler's. */
    double frac = (double)(rnd() % 1000) / 1000.0;
    int e = (int)(rnd() % 2150) - 1075;
    double sign = (rnd() & 1) ? 1 : -1;
    return ldexp(1.0 + frac, e) * sign;
  }
  default: return ldexp(1.0, (int)(rnd() % 2150) - 1075);
  }
}

static double bits64(uint64_t u) { double v; memcpy(&v, &u, 8); return v; }

/* The quotients of `gcc_boundaries` (VerifiedCC/C/SemTestsComplex.lean),
   with the bits the Lean test expects: checked against the compiler and
   the profile before the random quadruples. */
static const uint64_t fixed[][6] = {
  {0x0000000000000000ull, 0x7fefffffffffffffull, 0x0000000000000001ull, 0x3cb0000000000000ull,
   0x7ff0000000000000ull, 0x7ff0000000000000ull},
  {0x7fefffffffffffffull, 0x0000000000000000ull, 0x3cb0000000000000ull, 0x0000000000000001ull,
   0x7ff0000000000000ull, 0xfff0000000000000ull},
  {0x0010000000000000ull, 0x0010000000000000ull, 0x3fe0000000000000ull, 0x3fd0000000000001ull,
   0x0023333333333333ull, 0x000ccccccccccccdull},
  {0x0000000000000001ull, 0x3cb0000000000000ull, 0x7ff8000000000000ull, 0x7ff0000000000000ull,
   0x0000000000000000ull, 0x8000000000000000ull},
  /* `nan_sign_scaled`: (-0 + 1i)/(inf + NaN i), the NaN's sign read by the recovery. */
  {0x8000000000000000ull, 0x3ff0000000000000ull, 0x7ff0000000000000ull, 0x7ff8000000000000ull,
   0x0000000000000000ull, 0x0000000000000000ull},
  {0x8000000000000000ull, 0x3ff0000000000000ull, 0x7ff0000000000000ull, 0xfff8000000000000ull,
   0x8000000000000000ull, 0x0000000000000000ull},
  /* `annexG_f32_overflow`'s binary64 counterpart: (DBL_MAX + DBL_MAX i)/(inf + inf i) is +0 + 0i. */
  {0x7fefffffffffffffull, 0x7fefffffffffffffull, 0x7ff0000000000000ull, 0x7ff0000000000000ull,
   0x0000000000000000ull, 0x0000000000000000ull},
};

static float bits32(uint32_t u) { float v; memcpy(&v, &u, 4); return v; }

/* A raw binary32 encoding one time in four, else `x`. */
static float pick32(float x) { return rnd() % 4 == 0 ? bits32((uint32_t)rnd()) : x; }

/* `annexG_f32_overflow`: (FLT_MAX + FLT_MAX i)/(inf + inf i) is NaN + 0i. */
static const uint32_t fixed32[][6] = {
  {0x7f7fffffu, 0x7f7fffffu, 0x7f800000u, 0x7f800000u, 0xffc00000u, 0x00000000u},
};

static long check_fixed(void) {
  long bad = 0;
  for (size_t i = 0; i < sizeof fixed / sizeof fixed[0]; i++) {
    volatile double a = bits64(fixed[i][0]), b = bits64(fixed[i][1]), c = bits64(fixed[i][2]), d = bits64(fixed[i][3]);
    double ex = bits64(fixed[i][4]), ey = bits64(fixed[i][5]);
    double _Complex z = __builtin_complex((double)a, (double)b) / __builtin_complex((double)c, (double)d);
    double x, y;
    cdiv64(a, b, c, d, &x, &y);
    if (!same64(__real__ z, ex) || !same64(__imag__ z, ey) || !same64(x, ex) || !same64(y, ey)) {
      printf("fixed %zu: %a %a / %a %a: compiler %a %a, profile %a %a, expected %a %a\n", i, a, b, c, d,
             __real__ z, __imag__ z, x, y, ex, ey);
      bad++;
    }
  }
  for (size_t i = 0; i < sizeof fixed32 / sizeof fixed32[0]; i++) {
    volatile float a = bits32(fixed32[i][0]), b = bits32(fixed32[i][1]), c = bits32(fixed32[i][2]), d = bits32(fixed32[i][3]);
    float ex = bits32(fixed32[i][4]), ey = bits32(fixed32[i][5]);
    float _Complex z = __builtin_complex((float)a, (float)b) / __builtin_complex((float)c, (float)d);
    float x, y;
    cdiv32(a, b, c, d, &x, &y);
    if (!same32(__real__ z, ex) || !same32(__imag__ z, ey) || !same32(x, ex) || !same32(y, ey)) {
      printf("fixed32 %zu: %a %a / %a %a: compiler %a %a, profile %a %a, expected %a %a\n", i, a, b, c, d,
             __real__ z, __imag__ z, x, y, ex, ey);
      bad++;
    }
  }
  /* `mixed_vs_complex`: (inf + 1i) * 2.0 is inf + 2i, (inf + 1i) * (2 + 0i) is inf + NaN i. */
  {
    volatile double a = INFINITY, b = 1.0, x = 2.0, zero = 0.0;
    double _Complex p = __builtin_complex((double)a, (double)b);
    double _Complex r1 = p * (double)x, r2 = p * __builtin_complex((double)x, (double)zero);
    double px, py, qx, qy;
    px = a * x; py = b * x;
    cmul64(a, b, x, zero, &qx, &qy);
    if (!same64(__real__ r1, INFINITY) || !same64(__imag__ r1, 2.0) || !same64(px, INFINITY) || !same64(py, 2.0) ||
        !same64(__real__ r2, INFINITY) || !isnan(__imag__ r2) || !same64(qx, INFINITY) || !isnan(qy)) {
      printf("fixed mixed: compiler %a %a, %a %a; profile %a %a, %a %a\n", __real__ r1, __imag__ r1,
             __real__ r2, __imag__ r2, px, py, qx, qy);
      bad++;
    }
  }
  /* `sub_copy_table`: the imaginary part of z + x and z - x (x real) is z's own, bit for
     bit, and that of x - z its negation, for a signalling and a quiet NaN with a payload
     in both formats. */
  {
    static const uint64_t nan64[2] = {0x7FF0000000000123ull, 0xFFF8000000000456ull};
    static const uint32_t nan32[2] = {0x7F800123u, 0xFFC00456u};
    for (int j = 0; j < 2; j++) {
      volatile double a = 1.0, x = 1.0, b = bits64(nan64[j]), nb = bits64(nan64[j] ^ 0x8000000000000000ull);
      double _Complex p = __builtin_complex((double)a, (double)b);
      double _Complex r1 = p + (double)x, r2 = p - (double)x, r3 = (double)x - p;
      if (!raw64(__imag__ r1, b) || !raw64(__imag__ r2, b) || !raw64(__imag__ r3, nb)) {
        printf("fixed copy64 %d: compiler %a %a %a\n", j, __imag__ r1, __imag__ r2, __imag__ r3);
        bad++;
      }
      volatile float fa = 1.0f, fx = 1.0f, fb = bits32(nan32[j]), fnb = bits32(nan32[j] ^ 0x80000000u);
      float _Complex fp = __builtin_complex((float)fa, (float)fb);
      float _Complex f1 = fp + (float)fx, f2 = fp - (float)fx, f3 = (float)fx - fp;
      if (!raw32(__imag__ f1, fb) || !raw32(__imag__ f2, fb) || !raw32(__imag__ f3, fnb)) {
        printf("fixed copy32 %d: compiler %a %a %a\n", j, __imag__ f1, __imag__ f2, __imag__ f3);
        bad++;
      }
    }
  }
  printf("fixed: %ld mismatches of %zu\n", bad, sizeof fixed / sizeof fixed[0] + sizeof fixed32 / sizeof fixed32[0] + 1 + 4);
  return bad;
}

static uint64_t u64(double x) { uint64_t u; memcpy(&u, &x, 8); return u; }
static uint32_t u32(float x) { uint32_t u; memcpy(&u, &x, 4); return u; }
/* A result's bits, every NaN as the default quiet NaN: the NaN choice
   rule leaves a NaN result's sign and payload open, so the corpus
   records only that it is a NaN, and any compiler the profile describes
   reproduces it. */
static uint64_t n64(double x) { return isnan(x) ? 0x7FF8000000000000ull : u64(x); }
static uint32_t n32(float x) { return isnan(x) ? 0x7FC00000u : u32(x); }

/* `profile.c --corpus`: the compiler's products and quotients on the
   first CORPUS quadruples of each format, drawn as main draws them, as
   the Lean list literals of `gccCorpus64` and `gccCorpus32`
   (VerifiedCC/C/SemTestsComplex.lean, `gcc_corpus`, which checks the
   x86 run of `cmul` and `cdiv` against them directly). Each entry is
   `(a, b, c, d, re (p*q), im (p*q), re (p/q), im (p/q))`, a NaN result
   as the default quiet NaN (n64, n32); run.sh checks the Lean block is
   this output. The operands are the generator's, the same with every
   compiler (one draw per statement); a result differs only where the
   compiler's arithmetic is not the profile's. */
#define CORPUS 48
static void print_corpus(void) {
  uint64_t q64[CORPUS][8];
  uint32_t q32[CORPUS][8];
  for (int i = 0; i < CORPUS; i++) {
    volatile double a = pick(), b = pick(), c = pick(), d = pick();
    double _Complex p = __builtin_complex((double)a, (double)b), q = __builtin_complex((double)c, (double)d);
    double _Complex w = p * q, z = p / q;
    uint64_t e64[8] = {u64(a), u64(b), u64(c), u64(d), n64(__real__ w), n64(__imag__ w), n64(__real__ z), n64(__imag__ z)};
    memcpy(q64[i], e64, sizeof e64);
    float s0 = (float)ldexp(a, -(int)(rnd() % 900)), s1 = (float)b, s2 = (float)c, s3 = (float)ldexp(d, -(int)(rnd() % 900));
    volatile float fa = pick32(s0), fb = pick32(s1), fc = pick32(s2), fd = pick32(s3);
    float _Complex fp = __builtin_complex((float)fa, (float)fb), fq = __builtin_complex((float)fc, (float)fd);
    float _Complex fw = fp * fq, fz = fp / fq;
    uint32_t e32[8] = {u32(fa), u32(fb), u32(fc), u32(fd), n32(__real__ fw), n32(__imag__ fw), n32(__real__ fz), n32(__imag__ fz)};
    memcpy(q32[i], e32, sizeof e32);
  }
  printf("def gccCorpus64 : List (UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64 × UInt64) := [\n");
  for (int i = 0; i < CORPUS; i++) {
    printf("  (");
    for (int j = 0; j < 8; j++) printf("0x%016llX%s", (unsigned long long)q64[i][j], j < 7 ? ", " : "");
    printf(")%s\n", i < CORPUS - 1 ? "," : "]");
  }
  printf("def gccCorpus32 : List (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := [\n");
  for (int i = 0; i < CORPUS; i++) {
    printf("  (");
    for (int j = 0; j < 8; j++) printf("0x%08X%s", (unsigned)q32[i][j], j < 7 ? ", " : "");
    printf(")%s\n", i < CORPUS - 1 ? "," : "]");
  }
}

int main(int argc, char **argv) {
  long n = 20000000;
  if (argc > 1 && strcmp(argv[1], "--corpus") == 0) {
    print_corpus();
    return 0;
  }
  if (argc > 1) {
    char *end;
    errno = 0;
    n = strtol(argv[1], &end, 10);
    if (*argv[1] == '\0' || *end != '\0' || errno == ERANGE || n <= 0) {
      fprintf(stderr, "profile: the count must be a positive integer, not '%s'\n", argv[1]);
      return 2;
    }
  }
  long fixed_bad = check_fixed();
  long bad[6] = {0};
  const char *name[6] = {"double /", "double *", "float /", "float *", "double mixed", "float mixed"};
  for (long i = 0; i < n; i++) {
    volatile double a = pick(), b = pick(), c = pick(), d = pick();
    double _Complex p = __builtin_complex((double)a, (double)b), q = __builtin_complex((double)c, (double)d);
    double _Complex z = p / q, w = p * q;
    double x, y;
    cdiv64(a, b, c, d, &x, &y);
    if (!same64(x, __real__ z) || !same64(y, __imag__ z)) {
      if (bad[0]++ < 5) printf("double / %a %a / %a %a: compiler %a %a, profile %a %a\n", a, b, c, d, __real__ z, __imag__ z, x, y);
    }
    cmul64(a, b, c, d, &x, &y);
    if (!same64(x, __real__ w) || !same64(y, __imag__ w)) {
      if (bad[1]++ < 5) printf("double * %a %a * %a %a: compiler %a %a, profile %a %a\n", a, b, c, d, __real__ w, __imag__ w, x, y);
    }
    /* A real operand takes part as a real value (lean-c-frontend
       docs/AST.md, *Complex arithmetic*): z * x and x * z part by part,
       z / x part by part, x / z as (x + 0i) / z, and + and - (in both
       orders) on the real part only. */
    {
      volatile double xr = c;
      double _Complex m1 = p * (double)xr, m2 = (double)xr * p, m3 = p / (double)xr, m4 = (double)xr / p;
      double _Complex m5 = p + (double)xr, m6 = (double)xr - p, m7 = (double)xr + p, m8 = p - (double)xr;
      double ex[16], dx, dy;
      ex[0] = a * xr; ex[1] = b * xr; ex[2] = xr * a; ex[3] = xr * b; ex[4] = a / xr; ex[5] = b / xr;
      cdiv64(xr, 0.0, a, b, &dx, &dy); ex[6] = dx; ex[7] = dy;
      ex[8] = a + xr; ex[9] = b; ex[10] = xr - a; ex[11] = -b;
      ex[12] = xr + a; ex[13] = b; ex[14] = a - xr; ex[15] = b;
      double got[16] = {__real__ m1, __imag__ m1, __real__ m2, __imag__ m2, __real__ m3, __imag__ m3,
                        __real__ m4, __imag__ m4, __real__ m5, __imag__ m5, __real__ m6, __imag__ m6,
                        __real__ m7, __imag__ m7, __real__ m8, __imag__ m8};
      for (int k = 0; k < 16; k += 2)
        if (!same64(ex[k], got[k]) || !(k >= 8 ? raw64(ex[k + 1], got[k + 1]) : same64(ex[k + 1], got[k + 1]))) {
          if (bad[4]++ < 5) printf("double mixed %d: %a %a with %a: compiler %a %a, profile %a %a\n", k / 2, a, b, (double)xr,
                                   got[k], got[k + 1], ex[k], ex[k + 1]);
        }
    }
    /* Each float operand is a narrowed (and for two, scaled) binary64
       sample, or, one time in four, a raw binary32 encoding, so that
       signaling NaNs and every binary32 pattern reach the operations. */
    float s0 = (float)ldexp(a, -(int)(rnd() % 900)), s1 = (float)b, s2 = (float)c, s3 = (float)ldexp(d, -(int)(rnd() % 900));
    volatile float fa = pick32(s0), fb = pick32(s1), fc = pick32(s2), fd = pick32(s3);
    float _Complex fp = __builtin_complex((float)fa, (float)fb), fq = __builtin_complex((float)fc, (float)fd);
    float _Complex fz = fp / fq, fw = fp * fq;
    float fx, fy;
    cmul32(fa, fb, fc, fd, &fx, &fy);
    if (!same32(fx, __real__ fw) || !same32(fy, __imag__ fw)) {
      if (bad[3]++ < 5) printf("float * %a %a * %a %a: compiler %a %a, profile %a %a\n", fa, fb, fc, fd, __real__ fw, __imag__ fw, fx, fy);
    }
    cdiv32(fa, fb, fc, fd, &fx, &fy);
    if (!same32(fx, __real__ fz) || !same32(fy, __imag__ fz)) {
      if (bad[2]++ < 5) printf("float / %a %a / %a %a: compiler %a %a, profile %a %a\n", fa, fb, fc, fd, __real__ fz, __imag__ fz, fx, fy);
    }
    {
      volatile float xr = fc;
      float _Complex m1 = fp * (float)xr, m2 = (float)xr * fp, m3 = fp / (float)xr, m4 = (float)xr / fp;
      float _Complex m5 = fp + (float)xr, m6 = (float)xr - fp, m7 = (float)xr + fp, m8 = fp - (float)xr;
      float ex[16], dx, dy;
      ex[0] = fa * xr; ex[1] = fb * xr; ex[2] = xr * fa; ex[3] = xr * fb; ex[4] = fa / xr; ex[5] = fb / xr;
      cdiv32(xr, 0.0f, fa, fb, &dx, &dy); ex[6] = dx; ex[7] = dy;
      ex[8] = fa + xr; ex[9] = fb; ex[10] = xr - fa; ex[11] = -fb;
      ex[12] = xr + fa; ex[13] = fb; ex[14] = fa - xr; ex[15] = fb;
      float got[16] = {__real__ m1, __imag__ m1, __real__ m2, __imag__ m2, __real__ m3, __imag__ m3,
                       __real__ m4, __imag__ m4, __real__ m5, __imag__ m5, __real__ m6, __imag__ m6,
                       __real__ m7, __imag__ m7, __real__ m8, __imag__ m8};
      for (int k = 0; k < 16; k += 2)
        if (!same32(ex[k], got[k]) || !(k >= 8 ? raw32(ex[k + 1], got[k + 1]) : same32(ex[k + 1], got[k + 1]))) {
          if (bad[5]++ < 5) printf("float mixed %d: %a %a with %a: compiler %a %a, profile %a %a\n", k / 2, fa, fb, (float)xr,
                                   got[k], got[k + 1], ex[k], ex[k + 1]);
        }
    }
  }
  int fail = fixed_bad != 0;
  /* The mixed groups check eight operations on each quadruple. */
  for (int m = 0; m < 6; m++) {
    printf("%s: %ld mismatches of %ld\n", name[m], bad[m], m >= 4 ? 8 * n : n);
    fail |= bad[m] != 0;
  }
  return fail;
}
