/* In the slice since docs/design/ENUMS.md E3-ii: a pointer to an
   enumerated object passed as a trailing argument of an internal
   variadic definition, read back by va_arg at the same pointer type
   and at its compatible integer type's pointer (C17 7.16.1.1p2,
   6.7.2.2p4; E3-ii Codex round 4 P3), through a named int as va_start's
   parameter (7.16.1.4p4). Prints with putchar only (original work,
   Apache-2.0). */
#include <stdarg.h>
int putchar(int);
enum E { A = 3, B = 7, C = 250 };
static int pick(int n, ...) {
  va_list ap;
  va_start(ap, n);
  int s = 0;
  for (int i = 0; i < n; i++) {
    enum E *p = va_arg(ap, enum E *);
    s = s * 10 + (*p == C ? 9 : (int)*p);
  }
  unsigned *q = va_arg(ap, unsigned *);
  va_end(ap);
  return s * 10 + (int)(*q % 10);
}
int main(void) {
  enum E a = A, b = B, c = C;
  int r = pick(3, &a, &b, &c, &c);
  putchar('0' + r / 1000 % 10); putchar('0' + r / 100 % 10);
  putchar('0' + r / 10 % 10); putchar('0' + r % 10);
  putchar('\n');
  return 0;
}
