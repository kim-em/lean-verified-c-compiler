/* Outside the slice (original work, Apache-2.0): a variadic definition
   that reads its variadic arguments. Variadic definitions are in the
   slice (varargs-defs PR 1a), and so are va_start and va_end (PR 1b), but
   va_arg, which reads an argument, is not (Slice.checkExpr).
   expect: slice.expr */
#include <stdarg.h>
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int x = va_arg(ap, int);
  va_end(ap);
  return n + x;
}
