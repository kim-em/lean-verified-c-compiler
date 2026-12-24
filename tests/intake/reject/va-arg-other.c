/* Outside the slice (original work, Apache-2.0): va_arg at an
   enumerated type, a completeness limit (varargs-defs PR 2): the slice
   reads int, long, long long, their unsigned types, pointers and double.
   expect: slice.expr */
#include <stdarg.h>
enum E { A, B };
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  enum E x = va_arg(ap, enum E);
  va_end(ap);
  return x == B;
}
