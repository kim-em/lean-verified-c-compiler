/* Outside the slice (original work, Apache-2.0): va_arg at an
   enumerated type, through a va_list parameter (as va-arg.c). An
   enumerated type has no variadic class (C.vaClass,
   SemTestsVarargs.enum_va_paths), so until enums have one
   (docs/design/ENUMS.md, E5) the intake refuses it.
   expect: slice.expr */
#include <stdarg.h>
enum e { A, B };
enum e next(va_list ap) { return va_arg(ap, enum e); }
