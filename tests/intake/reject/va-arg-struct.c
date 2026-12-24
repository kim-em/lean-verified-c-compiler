/* Outside the slice (original work, Apache-2.0): va_arg at a structure
   type, a completeness limit (varargs-defs PR 2; the C varargs semantics
   has no rule that fetches an aggregate: vaWords gives it no words).
   expect: slice.expr */
#include <stdarg.h>
struct P { int a; int b; };
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  struct P x = va_arg(ap, struct P);
  va_end(ap);
  return x.a;
}
