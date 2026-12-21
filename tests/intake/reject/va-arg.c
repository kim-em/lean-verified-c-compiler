/* Outside the slice (original work, Apache-2.0): va_arg in a function
   that is not variadic, through a va_list parameter, so that the
   refusal of va_arg itself is tested apart from va_start's (variadic.c,
   a variadic definition, which the intake admits since varargs-defs
   PR 1a; C17 7.16.1.1; docs/C-SEMANTICS.md, the flexible-member
   compatibility entry; the va_list parameter is also slice.abi).
   expect: slice.expr */
#include <stdarg.h>
int next(va_list ap) { return va_arg(ap, int); }
