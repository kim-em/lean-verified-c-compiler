/* Outside the slice (original work, Apache-2.0): va_arg of a list passed
   to another function (ap decays to a pointer to it, which the callee
   may write through): a completeness limit (varargs-defs PR 2).
   expect: slice.va-arg-list */
#include <stdarg.h>
void vbar(va_list ap);
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  vbar(ap);
  int x = va_arg(ap, int);
  va_end(ap);
  return x;
}
