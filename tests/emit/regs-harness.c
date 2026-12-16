/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   C driver for the register fixture of the emission smoke test
   (tests/emit/smoke.sh): regsOuter(a) keeps a + 1000 in rbx across its
   call of regsInner(a), which computes 3a in rbx, and returns
   (a + 1000) + (3a + 1). It is called through regs_call
   (regs-shim.s), which puts sentinels in rbx, r12 and r13; they must
   hold them again after the return (System V: callee-saved). */
#include <stdio.h>
long regs_call(long x, long *out);
long regsInner(long);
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
  return 0;
}
