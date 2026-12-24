/* Outside the slice (original work, Apache-2.0): va_arg of a list whose
   address escapes, which the callee may have written (C17 7.16p3 and its
   footnote let f go on using ap after vfoo(&ap) returns): a completeness
   limit (varargs-defs PR 2).
   expect: slice.va-arg-list */
#include <stdarg.h>
void vfoo(va_list *pap);
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  vfoo(&ap);
  int x = va_arg(ap, int);
  va_end(ap);
  return x;
}
