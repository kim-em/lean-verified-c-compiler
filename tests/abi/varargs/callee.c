/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/callee.c: the GCC-compiled variadic callee of the
   varargs calls test (tests/abi/abi.py varargs). vmix reads its trailing
   arguments with va_arg at the types its kinds string names (i int, u
   unsigned, l long, m unsigned long, p pointer to int, read through, n
   pointer to int, 1 if null and 0 otherwise, d double, its 64 bits as an
   unsigned long, through memcpy, also recorded in order in vdbl_bits), and folds them into one
   value (a polynomial in unsigned arithmetic); vput stores the same
   fold of its arguments in vput_seen, for a call of a void function.
   vmix_al, vput_al and vmixd_al (al.S) count their entries and record the %al
   the callee is entered with first. vmix2 takes a named short first, and
   vmixd a named double.
   vclob folds as vmix does, then overwrites with 0xa5 every byte of the
   stack argument area it read (from the va_list's overflow_arg_area at
   va_start to where va_arg left it; GCC's x86-64 va_list, psABI 3.5.7,
   and a byte walk over the argument slots, both GNU target operations
   outside C17):
   the callee owns its stack arguments (psABI 3.2.3), so a caller must
   not rely on them after the call. */
#include <stdarg.h>
#include <string.h>

unsigned char vmix_al_seen;
unsigned char vput_al_seen;
unsigned char vmixd_al_seen;
unsigned vmix_al_entries;
unsigned vput_al_entries;
unsigned vmixd_al_entries;
unsigned long vput_seen;

/* The 64 bits of each double vfold read, in order (vdbl_n of them), and
   of vmixd's named double, for the caller to compare one by one (#868):
   the fold alone cannot tell some swaps and sign flips apart. */
unsigned long vdbl_bits[16];
unsigned vdbl_n;
unsigned long vmixd_named;

/* Through a pointer to the va_list, so that the caller may use it after
   (C17 7.16p3 and its footnote). */
static unsigned long vfold(const char *kinds, va_list *ap) {
  unsigned long acc = 17;
  for (const char *k = kinds; *k; k++) {
    unsigned long v = 0;
    switch (*k) {
    case 'i': v = (unsigned long)va_arg(*ap, int); break;
    case 'u': v = va_arg(*ap, unsigned); break;
    case 'l': v = (unsigned long)va_arg(*ap, long); break;
    case 'm': v = va_arg(*ap, unsigned long); break;
    case 'p': v = (unsigned long)*va_arg(*ap, int *); break;
    case 'n': v = va_arg(*ap, int *) == 0; break;
    case 'd': {
      double d = va_arg(*ap, double);
      memcpy(&v, &d, sizeof v);
      if (vdbl_n < 16) vdbl_bits[vdbl_n] = v;
      vdbl_n++;
      break;
    }
    default: v = 999999937UL; break;
    }
    acc = acc * 1000003UL + v;
  }
  return acc;
}

unsigned long vmix(const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned long acc = vfold(kinds, &ap);
  va_end(ap);
  return acc;
}

void vput(const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  vput_seen = vfold(kinds, &ap);
  va_end(ap);
}

/* A named short before the format: its value, then vfold's. */
unsigned long vmix2(short h, const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned long acc = (unsigned long)h * 1000003UL + vfold(kinds, &ap);
  va_end(ap);
  return acc;
}

/* A named double before the format (#868): its 64 bits, then vfold's, so
   that the trailing doubles must follow it in %xmm1 on (psABI 3.2.3). */
unsigned long vmixd(double h, const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned long hb;
  memcpy(&hb, &h, sizeof hb);
  vmixd_named = hb;
  unsigned long acc = hb * 1000003UL + vfold(kinds, &ap);
  va_end(ap);
  return acc;
}

/* Six named INTEGER parameters, so that the first va_arg reads the
   overflow area at once (psABI 3.5.7: gp_offset starts at 48): their
   fold, then vfold's. */
unsigned long vmix6(long a, long b, long c, long d, long e, const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned long acc = (unsigned long)a;
  acc = acc * 1000003UL + (unsigned long)b;
  acc = acc * 1000003UL + (unsigned long)c;
  acc = acc * 1000003UL + (unsigned long)d;
  acc = acc * 1000003UL + (unsigned long)e;
  acc = acc * 1000003UL + vfold(kinds, &ap);
  va_end(ap);
  return acc;
}

/* The addresses of the caller's values passed to vclob, kept so that
   the caller's compiler, which compiles caller.c apart from this file
   (the harness compiles each unit on its own), must take them as
   escaped: it reloads the values after any call of an external
   function, so check 13 reads its memory. */
signed char *vkeep_sc;
long *vkeep_l;
unsigned char *vkeep_uc;
unsigned long *vkeep_m;
short *vkeep_sh;
int *vkeep_x;

void vkeep(signed char *sc, long *l, unsigned char *uc, unsigned long *m, short *sh, int *x) {
  vkeep_sc = sc;
  vkeep_l = l;
  vkeep_uc = uc;
  vkeep_m = m;
  vkeep_sh = sh;
  vkeep_x = x;
}

/* The number of bytes vclob scribbled over, each counted once it reads
   back as the complement of its old value, so changed (the caller checks it: a vclob that scribbled nothing
   would make check 13 vacuous). */
unsigned vclob_scribbled;

/* vmix's fold, then the stack arguments it read are scribbled over. */
unsigned long vclob(const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned char *lo = ap->overflow_arg_area;
  unsigned long acc = vfold(kinds, &ap);
  unsigned char *hi = ap->overflow_arg_area;
  for (unsigned char *q = lo; q < hi; q++) {
    unsigned char old = *(volatile unsigned char *)q;
    *(volatile unsigned char *)q = (unsigned char)~old;
    if (*(volatile unsigned char *)q == (unsigned char)~old)
      vclob_scribbled++;
  }
  va_end(ap);
  return acc;
}
