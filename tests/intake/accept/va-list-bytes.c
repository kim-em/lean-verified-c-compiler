/* Original work, Apache-2.0. The admitted control of
   tests/intake/reject/va-end-bytes.c (varargs-defs PR 1a; docs/C-SEMANTICS.md,
   Variadic functions): a va_list object of a variadic definition, its
   gp_offset and fp_offset members written and read as unsigned ints
   (the System V x86-64 layout, psABI 3.5.7) and its bytes copied by
   __builtin_memcpy through the decayed pointers (C17 6.3.2.1p3,
   7.24.2.1p2), none of the varargs builtins used, is in the slice: the
   reject fixture's only refusals are its va_start and va_end. The other
   two members are copied indeterminate and never read. */
int putchar(int);
#include <stdarg.h>
static int f(int n, ...) {
  va_list ap;
  ap[0].gp_offset = 8u * (unsigned)n;
  ap[0].fp_offset = 48u;
  va_list copy;
  __builtin_memcpy(copy, ap, sizeof ap);
  return (int)(copy[0].gp_offset + copy[0].fp_offset);
}
int main(void) {
  int r = f(2, 5);
  putchar('0' + r / 10);
  putchar('0' + r % 10);
  putchar('\n');
  return 0;
}
