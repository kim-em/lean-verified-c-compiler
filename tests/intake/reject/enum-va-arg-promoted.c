/* Outside the slice (original work, Apache-2.0): va_arg at a GCC
   `packed` enumerated type compatible with unsigned short. Its argument
   arrives after the default argument promotions (C17 6.5.2.2p7) as
   int, a type the enumerated type is not compatible with, so the read
   is undefined (7.16.1.1p2); the intake refuses it
   (Slice.vaArgTyMsgIn?, docs/design/ENUMS.md E5). Read at int it is in
   (tests/intake/accept/enum-va.c).
   expect: slice.expr */
#include <stdarg.h>
enum __attribute__((packed)) h { H0 = 0, H300 = 300 };
int first(int n, ...) {
  va_list ap;
  va_start(ap, n);
  enum h x = va_arg(ap, enum h);
  va_end(ap);
  return x == H300;
}
