/* Outside the slice (original work, Apache-2.0): va_arg at short, a
   completeness limit (varargs-defs PR 2): a short argument arrives
   promoted to int (C17 6.5.2.2p7), so reading it as short is undefined
   (7.16.1.1p2); the slice reads the promoted types only. _Bool and the
   character types share the refusal's message.
   expect: slice.expr */
#include <stdarg.h>
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  short x = va_arg(ap, short);
  va_end(ap);
  return x;
}
