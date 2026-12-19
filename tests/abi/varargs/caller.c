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
   The %al of every call through a shim must be at most 8 (psABI 3.5.7:
   an upper bound on the vector registers used, which is 0 here); each
   shim counts its entries, and a call must enter its own shim once and
   the other not at all. A last call of vmix2, with a named short before
   the format (6.5.2.2p7: converted as if by assignment), checks a narrow
   named argument. It exits 0 on success, and for the failing call n (1
   to 9): n for a wrong value, 100 + n for a %al above 8, 200 + n for a
   call that did not enter its own shim exactly once, or entered the
   other one. */
unsigned long vmix_al(const char *kinds, ...);
void vput_al(const char *kinds, ...);
unsigned long vmix2(short h, const char *kinds, ...);
extern unsigned char vmix_al_seen;
extern unsigned char vput_al_seen;
extern unsigned vmix_al_entries;
extern unsigned vput_al_entries;
extern unsigned long vput_seen;

static unsigned long fold(unsigned long acc, unsigned long v) { return acc * 1000003UL + v; }

static void reset(void) {
  vmix_al_seen = 0xff;
  vput_al_seen = 0xff;
  vmix_al_entries = 0;
  vput_al_entries = 0;
}

/* A call's value, and, read through the pointers after the call, the
   entries of its own shim and of the other one and the %al its own shim
   recorded. */
static int check(unsigned long got, unsigned long want, unsigned *own, unsigned *other, unsigned char *seen, int n) {
  if (*own != 1 || *other != 0) return 200 + n;
  if (got != want) return n;
  if (*seen > 8) return 100 + n;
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
  int big = 70000;
  unsigned u = 4000000000u;
  long l = -5000000000L;
  unsigned long m = 18000000000000000000UL;
  unsigned long ml = 0;
  unsigned *mv = &vmix_al_entries;
  unsigned *pv = &vput_al_entries;
  int r;
  ml = ml - 5000000000UL;
  reset();
  if ((r = check(vmix_al(none), 17, mv, pv, &vmix_al_seen, 1))) return r;
  reset();
  if ((r = check(vmix_al(i1, -1), fold(17, 0 - 1UL), mv, pv, &vmix_al_seen, 2))) return r;
  reset();
  if ((r = check(vmix_al(iu, sc, u), fold(fold(17, 0 - 7UL), 4000000000UL), mv, pv, &vmix_al_seen, 3))) return r;
  reset();
  if ((r = check(vmix_al(ilm, uc, l, m), fold(fold(fold(17, 200), ml), m), mv, pv, &vmix_al_seen, 4))) return r;
  reset();
  if ((r = check(vmix_al(ipii, sh, &x, b, us), fold(fold(fold(fold(17, 0 - 30000UL), 123456), 1), 60000), mv, pv,
                 &vmix_al_seen, 5)))
    return r;
  reset();
  if ((r = check(vmix_al(five, 1, 2, 3, 4, l), fold(fold(fold(fold(fold(17, 1), 2), 3), 4), ml), mv, pv,
                 &vmix_al_seen, 6)))
    return r;
  reset();
  if ((r = check(vmix_al(ini, c, np, c2), fold(fold(fold(17, 65), 1), 90), mv, pv, &vmix_al_seen, 7))) return r;
  reset();
  vput_seen = 0;
  vput_al(iu, sc, u);
  if ((r = check(vput_seen, fold(fold(17, 0 - 7UL), 4000000000UL), pv, mv, &vput_al_seen, 8))) return r;
  /* 70000 converted to short is 4464 (C17 6.3.1.3p3, GCC's modulo). */
  if (vmix2(big, i1, -1) != fold(4464, fold(17, 0 - 1UL))) return 9;
  return 0;
}
