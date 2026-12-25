/* Outside the slice (original work, Apache-2.0): va_arg at an
   enumerated type, through a va_list parameter (as va-arg.c). The type
   is read at its compatible type since docs/design/ENUMS.md E5
   (C.vaTy, tests/intake/accept/enum-va.c), but a va_list parameter is
   outside the ABI relation's domain (slice.abi) and the operand is not
   an automatic va_list object of the function (slice.va-arg-list).
   expect: slice.va-arg-list */
#include <stdarg.h>
enum e { A, B };
enum e next(va_list ap) { return va_arg(ap, enum e); }
