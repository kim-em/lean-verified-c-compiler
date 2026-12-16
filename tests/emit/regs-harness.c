/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   C driver for the register fixture of the emission smoke test
   (tests/emit/smoke.sh): regsOuter(a) keeps a + 1000 in rbx across its
   call of regsInner(a), which computes 3a in rbx, and returns
   (a + 1000) + (3a + 1). It is called through regs_call
   (regs-shim.s), which puts sentinels in rbx, r12 and r13; they must
   hold them again after the return (System V: callee-saved).
   regsSix(x) = 6x + 21 holds x + 1 ... x + 6 in all six allocatable
   registers; regs_call6 puts sentinels in all six and returns them.
   regsViaCb(a) = (a + 1000) + inner(a) keeps a + 1000 in rbx across the
   foreign regs_cb, which uses rbx itself and calls back into regsInner.
   regsSwap(a, b, n) swaps a and b n times on a back edge (one in rbx,
   one spilled) and returns 1000 x + y. */
#include <stdio.h>
long regs_call(long x, long *out);
long regsInner(long);
long regs_call6(long x, long *out);
long regsViaCb(long);
long regsSwap(long, long, long);
int main(void) {
  static const long sentinel[3] = {0x5eed00005eed0001L, 0x5eed00005eed0002L, 0x5eed00005eed0003L};
  long xs[3] = {5, -7, 100000};
  for (int i = 0; i < 3; i++) {
    long out[3] = {0, 0, 0};
    long r = regs_call(xs[i], out);
    printf("outer(%ld) = %ld, sentinels %s\n", xs[i], r,
           out[0] == sentinel[0] && out[1] == sentinel[1] && out[2] == sentinel[2] ? "kept" : "LOST");
  }
  printf("inner(5) = %ld\n", regsInner(5));
  for (int i = 0; i < 3; i++) {
    long out[6] = {0, 0, 0, 0, 0, 0};
    long r = regs_call6(xs[i], out);
    int kept = 1;
    for (int k = 0; k < 6; k++)
      kept = kept && out[k] == (long)(0x5eed00005eed0011UL + (unsigned long)k);
    printf("six(%ld) = %ld, sentinels %s\n", xs[i], r, kept ? "kept" : "LOST");
  }
  for (int i = 0; i < 3; i++)
    printf("viaCb(%ld) = %ld\n", xs[i], regsViaCb(xs[i]));
  for (long n = 0; n < 4; n++)
    printf("swap(1, 2, %ld) = %ld\n", n, regsSwap(1, 2, n));
  return 0;
}
