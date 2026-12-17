/* Outside the slice (original work, Apache-2.0): the bytes of a va_list
   read after va_end. The semantics' va_end makes them indeterminate, so
   a use of them is undefined there, where C17 gives them unspecified
   values (7.16.1.3p2, 6.2.6.1p4; docs/C-SEMANTICS.md, Variadic
   functions; decision 72). Variadic definitions (slice.function) and the
   varargs builtins (slice.expr) are outside the slice.
   expect: slice.function */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  va_end(ap);
  va_list copy;
  __builtin_memcpy(&copy, &ap, sizeof ap);
  return n + ((unsigned char *)&copy)[0];
}
int main(void) { return f(1, 2); }
