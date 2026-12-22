/* Outside the slice: va_end in a function that is not variadic, on its
   va_list parameter, not an automatic va_list object of the function
   (Slice.checkVaUses, slice.expr; the va_list parameter is also
   slice.abi). A defined C17 execution would
   need va_end paired with va_start or va_copy in the same function
   (7.16p3, 7.16.1.3p2); accept/va-end-bytes.c has that form (original work,
   Apache-2.0; decision 72).
   expect: slice.expr */
#include <stdarg.h>
void g(va_list ap) { va_end(ap); }
