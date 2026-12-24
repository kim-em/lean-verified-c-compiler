/* Outside the slice (original work, Apache-2.0): va_arg at long double,
   a completeness limit (varargs-defs PR 2; __int128 and the complex
   types share the refusal's message).
   expect: slice.expr */
#include <stdarg.h>
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long double x = va_arg(ap, long double);
  va_end(ap);
  return x > 0;
}
