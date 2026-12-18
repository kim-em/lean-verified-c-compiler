/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/caller.c: the caller of the varargs calls test
   (tests/abi/quick.sh), compiled by the compiler under test and by gcc:
   calls of the GCC-compiled variadic vmix (through vmix_al, al.S) with
   none to five trailing arguments of the integer types and pointers,
   char, short and _Bool among them (promoted to int, C17 6.5.2.2p7),
   each checked against the value vmix's fold gives; and the %al of every
   call is 0, as the compiler under test sets it (no vector registers;
   psABI 3.5.7 asks for an upper bound, at most 8). It exits 0 on
   success, and with the failing check's number otherwise. */
long vmix_al(const char *kinds, ...);
extern unsigned char vmix_al_seen;

static long fold(long acc, long v) { return acc * 31 + v; }

static int check(long got, long want, int n) {
  if (got != want) return n;
  if (vmix_al_seen != 0) return 100 + n;
  return 0;
}

int main(void) {
  char none[] = "";
  char i1[] = "i";
  char iu[] = "iu";
  char ilm[] = "ilm";
  char ipiu[] = "ipiu";
  char five[] = "iiiil";
  signed char sc = -7;
  unsigned char uc = 200;
  short sh = -30000;
  unsigned short us = 60000;
  _Bool b = 1;
  int x = 123456;
  unsigned u = 4000000000u;
  long l = -5000000000L;
  unsigned long m = 18000000000000000000UL;
  int r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(none), 17, 1))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(i1, -1), fold(17, -1), 2))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(iu, sc, u), fold(fold(17, -7), 4000000000L), 3))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(ilm, uc, l, m), fold(fold(fold(17, 200), -5000000000L), (long)m), 4))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(ipiu, sh, &x, b, us), fold(fold(fold(fold(17, -30000), 123456), 1), 60000), 5)))
    return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(five, 1, 2, 3, 4, l), fold(fold(fold(fold(fold(17, 1), 2), 3), 4), -5000000000L), 6)))
    return r;
  return 0;
}
