/* Outside the slice: va_end in a function that is not variadic, so only
   the varargs builtins' refusal applies (original work, Apache-2.0;
   decision 72; see va-end-bytes.c).
   expect: slice.expr */
#include <stdarg.h>
void g(va_list ap) { va_end(ap); }
