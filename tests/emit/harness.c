/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   C driver for the emission smoke test (tests/emit/smoke.sh): calls the
   functions of the hand-built Mx unit `unit1` (VerifiedCC/Proof/Emit/Tests.lean)
   and prints their results. */
#include <stdio.h>
int add3(int, int, int);
int sumto(int);
long ops(long, long);
long volx(volatile unsigned char *);
extern const void *table[3];
extern char zeros[64];
static int nchk = 0;
void ext_check(long a, long b, long c, long d, long e, long f) {
  printf("chk%d %ld %ld %ld %ld %ld %ld\n", nchk++, a, b, c, d, e, f);
}
/* Reads its arguments as ints: the caller must have extended the 8- and
   16-bit ones to 32 bits by their signedness. */
void ext_small(int a, int b, int c, int d) { printf("small %d %d %d %d\n", a, b, c, d); }
int main(void) {
  printf("%d %d %d\n", add3(1, 2, 3), add3(-5, 7, -2), sumto(5));
  printf("%ld\n", ops(-100, 7));
  printf("%lx %d\n", (unsigned long)table[2], zeros[10]);
  printf("%d\n", table[1] == (const void *)sumto);
  /* table[0] is the address of the unit's counter (7): a relocated object
     address, in the non-PIE link and in the PIE. */
  printf("%d\n", *(const int *)table[0]);
  /* Volatile accesses: buf[2..3] = 0x8403 loaded (zero-extended), its
     low byte stored at buf[0], then the eight bytes loaded, plus vcount
     (0x89ABCDEF, zero-extended), plus 0x8403 (all 16 bits of the first
     load); and buf[4..5] = 05 06 copied to buf[5..6], so buf[4..7] =
     05 05 06 08 (buf[7] untouched). */
  unsigned char buf[8] = {1, 2, 3, 0x84, 5, 6, 7, 8};
  unsigned long vx = (unsigned long)volx(buf);
  printf("%lx %d %d %d %d %d\n", vx, buf[0], buf[4], buf[5], buf[6], buf[7]);
  return 0;
}
