/* Outside the slice (original work, Apache-2.0): va_arg at an
   enumerated type, through a va_list parameter (as va-arg.c). The
   intake refuses every va_arg node today (ExprNode.forbidden?), at the
   macro. In the semantics an enumerated type has no variadic class
   (C.vaClass, SemTestsVarargs.enum_va_paths), so va_arg at one is
   stuck; it is admitted only once the source gate changes and E5 gives
   enums a layout (docs/design/ENUMS.md).
   expect: slice.expr */
#include <stdarg.h>
enum e { A, B };
enum e next(va_list ap) { return va_arg(ap, enum e); }
