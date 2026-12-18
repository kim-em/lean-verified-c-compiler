/* Outside the slice (original work, Apache-2.0): va_arg in a function
   that is not variadic, through a va_list parameter, so that the
   refusal of va_arg itself is tested apart from slice.function's
   refusal of variadic definitions (variadic.c; C17 7.16.1.1;
   docs/C-SEMANTICS.md, the flexible-member compatibility entry).
   expect: slice.expr */
#include <stdarg.h>
int next(va_list ap) { return va_arg(ap, int); }
