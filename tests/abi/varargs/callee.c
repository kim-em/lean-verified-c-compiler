/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   tests/abi/varargs/callee.c: the GCC-compiled variadic callee of the
   varargs calls test (tests/abi/abi.py varargs). vmix reads its trailing
   arguments with va_arg at the types its kinds string names (i int, u
   unsigned, l long, m unsigned long, p pointer to int, read through, n
   pointer to int, 1 if null and 0 otherwise), and folds them into one
   value, so that a caller placing an argument wrongly gets another
   result; vmix_al (al.S) records the %al vmix is entered with first. */
#include <stdarg.h>

unsigned char vmix_al_seen;

long vmix(const char *kinds, ...) {
  va_list ap;
  long acc = 17;
  va_start(ap, kinds);
  for (const char *k = kinds; *k; k++) {
    long v = 0;
    switch (*k) {
    case 'i': v = va_arg(ap, int); break;
    case 'u': v = (long)va_arg(ap, unsigned); break;
    case 'l': v = va_arg(ap, long); break;
    case 'm': v = (long)va_arg(ap, unsigned long); break;
    case 'p': v = *va_arg(ap, int *); break;
    case 'n': v = va_arg(ap, int *) == 0; break;
    default: v = -1000000; break;
    }
    acc = acc * 31 + v;
  }
  va_end(ap);
  return acc;
}
