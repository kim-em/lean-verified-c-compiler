/* Outside the slice (original work, Apache-2.0): a variadic definition
   that reads its variadic arguments. Variadic definitions are in the
   slice (varargs-defs PR 1a), but the varargs builtins that read the
   arguments are not (Slice.checkExpr), here va_start, va_arg and va_end.
   expect: slice.expr */
#include <stdarg.h>
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int x = va_arg(ap, int);
  va_end(ap);
  return n + x;
}
