/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/callee.c: the GCC-compiled variadic callee of the
   varargs calls test (tests/abi/abi.py varargs). vmix reads its trailing
   arguments with va_arg at the types its kinds string names (i int, u
   unsigned, l long, m unsigned long, p pointer to int, read through, n
   pointer to int, 1 if null and 0 otherwise), and folds them into one
   value (a polynomial in unsigned arithmetic); vput stores the same
   fold of its arguments in vput_seen, for a call of a void function.
   vmix_al and vput_al (al.S) count their entries and record the %al
   the callee is entered with first. vmix2 takes a named short first.
   vclob folds as vmix does, then overwrites with 0xa5 every byte of the
   stack argument area it read (from the va_list's overflow_arg_area at
   va_start to where va_arg left it; GCC's x86-64 va_list, psABI 3.5.7):
   the callee owns its stack arguments (psABI 3.2.3), so a caller must
   not rely on them after the call. */
#include <stdarg.h>

unsigned char vmix_al_seen;
unsigned char vput_al_seen;
unsigned vmix_al_entries;
unsigned vput_al_entries;
unsigned long vput_seen;

static unsigned long vfold(const char *kinds, va_list ap) {
  unsigned long acc = 17;
  for (const char *k = kinds; *k; k++) {
    unsigned long v = 0;
    switch (*k) {
    case 'i': v = (unsigned long)va_arg(ap, int); break;
    case 'u': v = va_arg(ap, unsigned); break;
    case 'l': v = (unsigned long)va_arg(ap, long); break;
    case 'm': v = va_arg(ap, unsigned long); break;
    case 'p': v = (unsigned long)*va_arg(ap, int *); break;
    case 'n': v = va_arg(ap, int *) == 0; break;
    default: v = 999999937UL; break;
    }
    acc = acc * 1000003UL + v;
  }
  return acc;
}

unsigned long vmix(const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned long acc = vfold(kinds, ap);
  va_end(ap);
  return acc;
}

void vput(const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  vput_seen = vfold(kinds, ap);
  va_end(ap);
}

/* A named short before the format: its value, then vfold's. */
unsigned long vmix2(short h, const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned long acc = (unsigned long)h * 1000003UL + vfold(kinds, ap);
  va_end(ap);
  return acc;
}

/* vmix's fold, then the stack arguments it read are scribbled over. */
unsigned long vclob(const char *kinds, ...) {
  va_list ap;
  va_start(ap, kinds);
  unsigned char *lo = ap->overflow_arg_area;
  unsigned long acc = vfold(kinds, ap);
  unsigned char *hi = ap->overflow_arg_area;
  for (unsigned char *q = lo; q < hi; q++) *q = 0xa5;
  va_end(ap);
  return acc;
}
