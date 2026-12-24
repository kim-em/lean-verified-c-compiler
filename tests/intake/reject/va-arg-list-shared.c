/* Outside the slice (original work, Apache-2.0): va_arg of a shared
   va_list, which another function may have written (a foreign forward
   that va_copies its argument into saved and calls consume before its
   va_end, C17 7.16.1.2p2): a completeness limit (varargs-defs PR 2).
   expect: slice.va-arg-list */
#include <stdarg.h>
va_list saved;
int forward(va_list ap);
int consume(void) {
  return va_arg(saved, int);
}
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int r = forward(ap);
  va_end(ap);
  return r;
}
