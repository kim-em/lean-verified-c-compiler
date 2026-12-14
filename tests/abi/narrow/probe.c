/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.
   tests/abi/narrow/probe.c: the driver of the narrow-integer ABI test,
   compiled by gcc. It calls narrow.c's functions directly (gcc's
   argument passing) and through abi_probe_call (tests/abi/abi_asm.S),
   with garbage in every register bit above each argument's width and
   sentinels in the callee-saved registers; and it checks the narrow
   results as gcc reads them and with garbage cleared by hand; n_out
   checks the unit's own outgoing narrow arguments (ext.S). Prints
   "narrow abi ok" and exits 0, or prints each failing site and exits 1.
   With the argument "values", the checks that index n_tab with an
   argument (n_index) are skipped: a callee that relies on extended
   arguments may then read far outside the table, and the negative
   control (tests/abi/abi.py narrow) needs a mismatch it can observe,
   not a crash. */
#include <stdio.h>
#include <stdint.h>

int abi_probe_bad, abi_align_bad, abi_align_site, abi_clobber_misaligned;
void abi_clobber_entered(int v) { (void)v; }
long abi_probe_call(void *fn, const long *regs, const long *stack, long nstack);

long n_wide(signed char a, unsigned char b, short c, unsigned short d, char e, unsigned f);
int n_mix(unsigned short a, signed char b, unsigned char c, short d, int e, unsigned f);
extern int n_tab[300];
int n_index(unsigned char i, signed char j, short k, unsigned short l);
signed char n_ret_sc(int v);
unsigned char n_ret_uc(int v);
char n_ret_c(long v);
short n_ret_s(unsigned v);
unsigned short n_ret_us(long v);
unsigned n_ret_u(long v);
_Bool n_ret_b(long v);
int n_calls(void);
int n_out(int k);

static int fails;
static void check(int ok, const char *site) {
  if (!ok) { printf("FAIL %s\n", site); fails++; }
}

/* A value of `bits` bits with garbage above it. */
static long dirty(long v, int bits, uint64_t g) {
  uint64_t m = bits == 64 ? ~0ul : (1ul << bits) - 1;
  return (long)(((uint64_t)v & m) | (g & ~m));
}

static long wide_ref(long x, long y, long z, long w, long v, long u) {
  return ((((x * 1000 + y) * 100000 + z) ^ (w << 20)) + v * 7) ^ (u << 13);
}

static long call6(void *fn, long a, long b, long c, long d, long e, long f) {
  long regs[6] = {a, b, c, d, e, f};
  long none[1] = {0};
  int before = abi_probe_bad;
  long r = abi_probe_call(fn, regs, none, 0);
  check(abi_probe_bad == before, "callee-saved registers and %rsp preserved");
  return r;
}

int main(int argc, char **argv) {
  int values_only = argc > 1 && argv[1][0] == 'v';
  static const uint64_t garbage[3] = {0x5bd1e995deadbe00ul, 0xfffffffffffffff0ul, 0x8000000180000000ul};
  static const long sc[4] = {-128, -1, 0, 127}, uc[4] = {0, 1, 200, 255}, ss[4] = {-32768, -2, 7, 32767};
  static const long us[4] = {0, 65535, 40000, 3}, uu[4] = {0, 4294967295l, 2147483648l, 9};
  for (int i = 0; i < 300; i++) n_tab[i] = i * 7 - 1000;
  for (int k = 0; k < 4; k++) {
    long a = sc[k], b = uc[k], c = ss[k], d = us[k], e = sc[3 - k], f = uu[k];
    long ref = wide_ref(a, b, c, d, e, f);
    check(n_wide(a, b, c, d, e, f) == ref, "n_wide, called by gcc");
    for (int g = 0; g < 3; g++) {
      uint64_t x = garbage[g];
      check(call6((void *)n_wide, dirty(a, 8, x), dirty(b, 8, ~x), dirty(c, 16, x), dirty(d, 16, x >> 1),
                  dirty(e, 8, x << 3), dirty(f, 32, x)) == ref,
            "n_wide: narrow arguments with garbage above their width");
      long mref = d * 3 + a * 5 + b * 7 + c * 11 + (((int)f) >> 4) + (int)(((unsigned)f) >> 8);
      check(n_mix(d, a, b, c, (int)f, (unsigned)f) == (int)mref, "n_mix, called by gcc");
      check((int)call6((void *)n_mix, dirty(d, 16, x), dirty(a, 8, x), dirty(b, 8, x), dirty(c, 16, ~x),
                       dirty((int)f, 32, x), dirty(f, 32, ~x)) == (int)mref,
            "n_mix: narrow arguments with garbage above their width");
      if (values_only) continue;
      long i = b % 150, j = a / 2, kk = c % 100, l = d % 300;
      int iref = n_tab[150 + j] + n_tab[i] + n_tab[150 + kk] + n_tab[l];
      check(n_index(i, j, kk, l) == iref, "n_index, called by gcc");
      check((int)call6((void *)n_index, dirty(i, 8, x), dirty(j, 8, x), dirty(kk, 16, x), dirty(l, 16, x), 0, 0) == iref,
            "n_index: narrow indices with garbage above their width");
    }
    int v = (int)(a * 1000 + f);
    check(n_ret_sc(v) == (signed char)v, "n_ret_sc result");
    check(n_ret_uc(v) == (unsigned char)v, "n_ret_uc result");
    check(n_ret_c((long)f << 20) == (char)((long)f << 20), "n_ret_c result");
    check(n_ret_s((unsigned)f) == (short)(unsigned)f, "n_ret_s result");
    check(n_ret_us(-f) == (unsigned short)-f, "n_ret_us result");
    check(n_ret_u(-f * 3) == (unsigned)(-f * 3), "n_ret_u result");
    /* The results' low bits, through the probe (the high bits are the
       callee's to choose). */
    check((signed char)call6((void *)n_ret_sc, dirty(v, 32, garbage[k % 3]), 0, 0, 0, 0, 0) == (signed char)v,
          "n_ret_sc result through the probe");
    check((unsigned short)call6((void *)n_ret_us, -f, 0, 0, 0, 0, 0) == (unsigned short)-f,
          "n_ret_us result through the probe");
  }
  /* A _Bool result: the whole low byte is 0 or 1 (psABI: bits 1 to 7 are
     zero), also for an argument nonzero only above its low 8 or 32 bits.
     Explicit, representable inputs (no shift of a negative value or out
     of range, C17 6.5.7p4). */
  {
    static const long bv[] = { 0, 1, 2, 256, -1, 1L << 32, 1L << 40, -256 };
    for (unsigned j = 0; j < sizeof bv / sizeof bv[0]; j++) {
      _Bool want = bv[j] != 0;
      check(n_ret_b(bv[j]) == want, "n_ret_b result");
      check((unsigned char)call6((void *)n_ret_b, bv[j], 0, 0, 0, 0, 0) == want,
            "n_ret_b result through the probe: bits 1 to 7 zero");
    }
  }
  check(n_calls() == 0, "n_calls: narrow results with garbage above their width, widened by the caller");
  int out = n_out(0);
  if (out) printf("n_out: argument mask %#x\n", out);
  check(out == 0, "n_out: narrow arguments to foreign callees extended to 32 bits");
  if (fails) return 1;
  printf("narrow abi ok\n");
  return 0;
}
