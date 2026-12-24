/* Outside the slice (original work, Apache-2.0): va_arg through a
   pointer to a volatile va_list, a completeness limit (varargs-defs PR
   2): the slice reads a va_list structure that is neither const nor
   volatile.
   expect: slice.expr */
#include <stdarg.h>
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  volatile va_list *q = (volatile va_list *)&ap;
  int x = va_arg(*q, int);
  va_end(ap);
  return x;
}
