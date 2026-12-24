/* Outside the slice (original work, Apache-2.0): va_arg of a copy of a
   list that another function may have written (forward reads ap with
   va_arg before the copy, C17 7.16p3, 7.16.1.2p2): the copy is no list
   only this function wrote, so it is refused as the list itself would
   be, at its declaration (line 11, which tests/run.sh pins), a
   completeness limit (varargs-defs PR 3, Slice.vaTainted).
   expect: slice.va-arg-list */
#include <stdarg.h>
int forward(va_list ap);
int first(int n, ...) {
  va_list ap, aq;
  va_start(ap, n);
  int r = forward(ap);
  va_copy(aq, ap);
  r += va_arg(aq, int);
  va_end(aq);
  va_end(ap);
  return r;
}
