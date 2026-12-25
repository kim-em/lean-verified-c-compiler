/* Outside the slice (original work, Apache-2.0): va_arg at an
   enumerated type outside the slice (a GNU one with a constant needing
   128 bits), a completeness limit (varargs-defs PR 2): the slice reads
   int, long, long long, their unsigned types, pointers, double and the
   enumerated types of the slice, at their compatible integer types.
   expect: slice.expr */
#include <stdarg.h>
enum E { A = 0, B = (__int128)1 << 70 };
int first(int n, ...) {
  va_list ap; va_start(ap, n); (void)va_arg(ap, enum E);
  va_end(ap);
  return n;
}
