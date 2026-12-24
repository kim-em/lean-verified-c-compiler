/* Outside the slice (original work, Apache-2.0): va_arg at float, a
   completeness limit (varargs-defs PR 2): a float argument arrives
   promoted to double (C17 6.5.2.2p7), so reading it as float is
   undefined (7.16.1.1p2), and the slice reads double only.
   expect: slice.expr */
#include <stdarg.h>
float first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  float x = va_arg(ap, float);
  va_end(ap);
  return x;
}
