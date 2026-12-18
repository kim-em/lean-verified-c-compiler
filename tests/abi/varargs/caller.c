/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/caller.c: the caller of the varargs calls test
   (tests/abi/abi.py varargs, run by tests/abi/quick.sh), compiled by the
   compiler under test and by gcc: calls of the GCC-compiled variadic vmix
   (through vmix_al, al.S) with none to five trailing arguments of the
   integer types and pointers (plain, signed and unsigned char, short and
   _Bool among them, which C17 6.5.2.2p7 promotes to int), each checked
   against the value vmix's fold gives (a polynomial in unsigned
   arithmetic, so that an argument in another register, or with wrong
   bits in the width va_arg reads, almost surely changes it; a pointer is
   observed by what it points to, or by whether it is null), and a call
   of the void vput (through vput_al), whose fold the callee stores in
   vput_seen. That
   the frontend promotes a narrow argument is not observable here (the
   emitter extends narrow arguments to 32 bits whatever their type); it is
   the intake's (Slice.checkConv, defaultArgPromotion) and the frontend's.
   The %al of every call must be at most 8 (psABI 3.5.7: an upper bound on
   the vector registers used, which is 0 here); vmix_al_seen starts at
   0xff, so a call that does not reach vmix_al or vput_al fails too. It exits 0 on
   success, the failing call's number (1 to 8) for a wrong value, and 100
   plus it for a %al above 8. */
unsigned long vmix_al(const char *kinds, ...);
void vput_al(const char *kinds, ...);
extern unsigned char vmix_al_seen;
extern unsigned long vput_seen;

static unsigned long fold(unsigned long acc, unsigned long v) { return acc * 1000003UL + v; }

static int check(unsigned long got, unsigned long want, int n) {
  if (got != want) return n;
  if (vmix_al_seen > 8) return 100 + n;
  return 0;
}

int main(void) {
  char none[] = "";
  char i1[] = "i";
  char iu[] = "iu";
  char ini[] = "ini";
  char ilm[] = "ilm";
  char ipii[] = "ipii";
  char five[] = "iiiil";
  char c = 65;
  char c2 = 90;
  signed char sc = -7;
  int *np = 0;
  unsigned char uc = 200;
  short sh = -30000;
  unsigned short us = 60000;
  _Bool b = 1;
  int x = 123456;
  unsigned u = 4000000000u;
  long l = -5000000000L;
  unsigned long m = 18000000000000000000UL;
  unsigned long ml = 0;
  int r;
  ml = ml - 5000000000UL;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(none), 17, 1))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(i1, -1), fold(17, 0 - 1UL), 2))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(iu, sc, u), fold(fold(17, 0 - 7UL), 4000000000UL), 3))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(ilm, uc, l, m), fold(fold(fold(17, 200), ml), m), 4))) return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(ipii, sh, &x, b, us), fold(fold(fold(fold(17, 0 - 30000UL), 123456), 1), 60000), 5)))
    return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(five, 1, 2, 3, 4, l), fold(fold(fold(fold(fold(17, 1), 2), 3), 4), ml), 6)))
    return r;
  vmix_al_seen = 0xff;
  if ((r = check(vmix_al(ini, c, np, c2), fold(fold(fold(17, 65), 1), 90), 7))) return r;
  vput_seen = 0;
  vmix_al_seen = 0xff;
  vput_al(iu, sc, u);
  if ((r = check(vput_seen, fold(fold(17, 0 - 7UL), 4000000000UL), 8))) return r;
  return 0;
}
