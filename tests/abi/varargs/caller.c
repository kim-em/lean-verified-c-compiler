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
   the other not at all. Call 9, of vmix2, with a named short before
   the format (6.5.2.2p7: converted as if by assignment), checks a narrow
   named argument. Calls 10, 11 and 14 pass 22, 8 and 7 arguments in all
   through vmix_al, so that the seventh and later are on the stack (psABI 3.2.3:
   eightbytes in order from the lowest address, a narrow one in the low
   bytes of its eightbyte; call 14's one stack argument alone in its
   slot). Call 12, of vclob, passes 12, which the callee folds and then
   overwrites in place (check 15: it scribbled the 48 bytes of its six
   stack arguments); check 13 then rereads the values the caller passed,
   which must be intact (the area is the callee's, psABI 3.2.3: it is
   the bottom of the caller's frame, lean-cc's outgoing area, and the
   caller's locals, spills, saves and return address are above it). Their addresses escape to vkeep, in
   another unit, before the call, so that the caller's compiler, which
   compiles this unit on its own (as the harness does), reloads them
   from memory after it. Call 16, of vmix6, has six named
   parameters, so that the callee's first va_arg reads the overflow
   area. Calls 9, 12 and 16 are direct, through no shim, so
   they have no shim or %al check (call 12 has checks 13 and 15). It exits 0 on success, and for the
   failing call n (1 to 12, 14 and 16 to 21): n for a wrong value; for a call
   through a shim (1 to 8, 10, 11, 14 and 17 to 21), 100 + n for a %al above 8 and
   200 + n for a call that did not enter its own shim exactly once, or
   entered another one; for calls 17 to 21, which pass floating
   arguments (#868), 150 + n for a %al below their number, these three
   checked before the value (check_sse); 13 if a value
   the caller passed to vclob changed; and 15 if vclob did not scribble
   its 48 bytes. Call 21 goes through vmixd_al, the shim of vmixd, which
   takes a named double. */
unsigned long vmix_al(const char *kinds, ...);
void vput_al(const char *kinds, ...);
unsigned long vmix2(short h, const char *kinds, ...);
unsigned long vclob(const char *kinds, ...);
unsigned long vmix6(long a, long b, long c, long d, long e, const char *kinds, ...);
unsigned long vmixd_al(double h, const char *kinds, ...);
void vkeep(signed char *sc, long *l, unsigned char *uc, unsigned long *m, short *sh, int *x);
extern unsigned vclob_scribbled;
extern unsigned char vmix_al_seen;
extern unsigned char vput_al_seen;
extern unsigned char vmixd_al_seen;
extern unsigned vmixd_al_entries;
extern unsigned long vdbl_bits[16];
extern unsigned vdbl_n;
extern unsigned long vmixd_named;
extern unsigned vmix_al_entries;
extern unsigned vput_al_entries;
extern unsigned long vput_seen;

static unsigned long fold(unsigned long acc, unsigned long v) { return acc * 1000003UL + v; }

static double half(double x) { return x / 2; }

/* The binary64 bits of the doubles the floating calls pass (IEEE 754:
   sign, 11-bit exponent biased by 1023, 52-bit fraction). */
#define B_3_25 0x400A000000000000UL
#define B_1_5 0x3FF8000000000000UL
#define B_M0_125 0xBFC0000000000000UL
#define B_0_5 0x3FE0000000000000UL
#define B_2_5 0x4004000000000000UL
#define B_M0_25 0xBFD0000000000000UL
#define B_1000 0x408F400000000000UL
#define B_1_625 0x3FFA000000000000UL
#define B_0_0625 0x3FB0000000000000UL

static void reset(void) {
  vmix_al_seen = 0xff;
  vput_al_seen = 0xff;
  vmix_al_entries = 0;
  vput_al_entries = 0;
  vmixd_al_seen = 0xff;
  vmixd_al_entries = 0;
  vdbl_n = 0;
  vmixd_named = 0;
}

/* The shims' entries: the call's own shim once, and no other (the three
   counts' sum is 1). */
static int entered_own(unsigned *own) {
  return *own == 1 && vmix_al_entries + vput_al_entries + vmixd_al_entries == 1;
}

/* The doubles vfold read, by position: exactly n of them, the i-th with
   the bits want[i]. */
static int dbls_are(const unsigned long *want, unsigned n) {
  if (vdbl_n != n) return 0;
  for (unsigned i = 0; i < n; i++)
    if (vdbl_bits[i] != want[i]) return 0;
  return 1;
}

/* A call's value, and, read through the pointers after the call, the
   entries of its own shim and of the other one and the %al its own shim
   recorded. */
static int check(unsigned long got, unsigned long want, unsigned *own, unsigned *other, unsigned char *seen, int n) {
  if (*own != 1 || *other != 0 || !entered_own(own)) return 200 + n;
  if (got != want) return n;
  if (*seen > 8) return 100 + n;
  return 0;
}

/* check's, for a call passing sse arguments of class SSE (#868), with
   %al checked before the value: at most 8 (100 + n) and at least sse
   (150 + n; psABI 3.5.7: an upper bound on the vector registers used),
   since GCC's -O0 callee here, entered with %al zero, skips saving the
   vector registers, so its va_arg may read stale bytes (which can happen
   to equal the expected ones); entered with a nonzero count too low it
   saves the registers its va_arg reads, and only this check sees it. The value
   is the fold and, one by one in order, the ndbl doubles vfold read
   (dbls, their bits). */
static int check_sse(unsigned long got, unsigned long want, unsigned *own, unsigned *other, unsigned char *seen,
                     unsigned char sse, const unsigned long *dbls, unsigned ndbl, int n) {
  if (*own != 1 || *other != 0 || !entered_own(own)) return 200 + n;
  if (*seen > 8) return 100 + n;
  if (*seen < sse) return 150 + n;
  if (got != want || !dbls_are(dbls, ndbl)) return n;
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
  char k21[] = "iiiiiiiulmpniiiiiiulp";
  char k7[] = "ilimnii";
  char k11[] = "iiiiiilimip";
  char k6[] = "iiiiil";
  char ilm2[] = "lim";
  char dk[] = "d";
  char idldi[] = "idldi";
  char d8[] = "ddddddddi";
  char i8d2[] = "iiiiiiildd";
  char d7[] = "ddddddd";
  /* The bits of the doubles each floating call passes, in order. */
  unsigned long w17[1] = {B_3_25};
  unsigned long w18[2] = {B_1_5, B_M0_125};
  unsigned long w19[8] = {B_0_5, B_1_5, B_3_25, B_2_5, B_M0_25, B_1000, B_1_625, B_0_0625};
  unsigned long w20[2] = {B_3_25, B_1_5};
  unsigned long w21[7] = {B_0_5, B_1_5, B_M0_25, B_1000, B_2_5, B_0_0625, B_1_625};
  double dv = 3.25;
  float fv = 1.5f;
  unsigned long w = 0;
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
  w = 17;
  w = fold(w, 65);
  w = fold(w, 0 - 7UL);
  w = fold(w, 200);
  w = fold(w, 0 - 30000UL);
  w = fold(w, 60000);
  w = fold(w, 1);
  w = fold(w, 123456);
  w = fold(w, 4000000000UL);
  w = fold(w, ml);
  w = fold(w, m);
  w = fold(w, 123456);
  w = fold(w, 1);
  w = fold(w, 90);
  w = fold(w, 0 - 30000UL);
  w = fold(w, 0 - 7UL);
  w = fold(w, 200);
  w = fold(w, 60000);
  w = fold(w, 70000);
  w = fold(w, 4000000000UL);
  w = fold(w, ml);
  w = fold(w, 123456);
  reset();
  if ((r = check(vmix_al(k21, c, sc, uc, sh, us, b, x, u, l, m, &x, np, c2, sh, sc, uc, us, big, u, l, &x), w, mv, pv,
                 &vmix_al_seen, 10)))
    return r;
  w = fold(fold(fold(fold(fold(fold(fold(17, 0 - 30000UL), ml), 200), m), 1), 65), 60000);
  reset();
  if ((r = check(vmix_al(k7, sh, l, uc, m, np, c, us), w, mv, pv, &vmix_al_seen, 11))) return r;
  w = 17;
  w = fold(w, 1);
  w = fold(w, 2);
  w = fold(w, 3);
  w = fold(w, 4);
  w = fold(w, 5);
  w = fold(w, 0 - 7UL);
  w = fold(w, ml);
  w = fold(w, 200);
  w = fold(w, m);
  w = fold(w, 0 - 30000UL);
  w = fold(w, 123456);
  vkeep(&sc, &l, &uc, &m, &sh, &x);
  vclob_scribbled = 0;
  if (vclob(k11, 1, 2, 3, 4, 5, sc, l, uc, m, sh, &x) != w) return 12;
  if (vclob_scribbled != 48) return 15;
  if (sc != -7 || l != -5000000000L || uc != 200 || m != 18000000000000000000UL || sh != -30000 || x != 123456)
    return 13;
  /* Seven in all: one stack argument, alone in its slot. */
  w = fold(fold(fold(fold(fold(fold(17, 1), 2), 3), 4), 5), ml);
  reset();
  if ((r = check(vmix_al(k6, 1, 2, 3, 4, 5, l), w, mv, pv, &vmix_al_seen, 14))) return r;
  /* Six named parameters: every trailing argument is on the stack, the
     first a distinctive long. */
  w = fold(fold(fold(fold(fold(1, 2), 3), 4), 5), fold(fold(fold(17, ml), 0 - 30000UL), m));
  if (vmix6(1, 2, 3, 4, 5, ilm2, l, sh, m) != w) return 16;
  /* Floating trailing arguments (#868), in %xmm0-%xmm7 in order (psABI
     3.2.3), each read back by va_arg as its 64 bits (B_ below): a
     double, a float promoted to double (C17 6.5.2.2p7) and a negative
     one among integer arguments (calls 17, 18); eight, the most the
     slice passes (19); two after eight trailing INTEGER arguments, so
     that with kinds the seventh to ninth INTEGER operands are on the
     stack (20); and seven after a named double, through vmixd, the
     trailing ones from %xmm1 on (21). Each double is compared by
     position, as well as through the fold. */
  reset();
  if ((r = check_sse(vmix_al(dk, dv), fold(17, B_3_25), mv, pv, &vmix_al_seen, 1, w17, 1, 17))) return r;
  w = fold(fold(fold(fold(fold(17, 0 - 7UL), B_1_5), ml), B_M0_125), 123456);
  reset();
  if ((r = check_sse(vmix_al(idldi, sc, fv, l, -0.125, x), w, mv, pv, &vmix_al_seen, 2, w18, 2, 18))) return r;
  w = 17;
  for (int i = 0; i < 8; i++) w = fold(w, w19[i]);
  w = fold(w, 65);
  reset();
  if ((r = check_sse(vmix_al(d8, 0.5, fv, dv, half(5.0), -0.25, 1e3, dv / 2, 0.0625, c), w, mv, pv, &vmix_al_seen, 8,
                     w19, 8, 19)))
    return r;
  w = fold(fold(fold(fold(fold(fold(fold(fold(fold(fold(17, 1), 2), 3), 4), 5), 6), 7), ml), B_3_25), B_1_5);
  reset();
  if ((r = check_sse(vmix_al(i8d2, 1, 2, 3, 4, 5, 6, 7, l, dv, fv), w, mv, pv, &vmix_al_seen, 2, w20, 2, 20))) return r;
  w = 17;
  for (int i = 0; i < 7; i++) w = fold(w, w21[i]);
  w = B_3_25 * 1000003UL + w;
  reset();
  if ((r = check_sse(vmixd_al(dv, d7, 0.5, fv, -0.25, 1e3, half(5.0), 0.0625, dv / 2), w, &vmixd_al_entries, mv,
                     &vmixd_al_seen, 8, w21, 7, 21)))
    return r;
  if (vmixd_named != B_3_25) return 21;
  return 0;
}
