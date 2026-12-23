/* Original work, Apache-2.0. va_copy in a variadic definition
   (varargs-defs PR 3): copies of a started list read the same arguments
   from the same one on as the list does (C17 7.16.1.2p2), whichever is
   read first, in the registers and, past six INTEGER ones, the
   overflow area; a copy of a copy, a copy over a list already copied
   into and a copy of a list onto itself (24 bytes moved as they are,
   docs/C-SEMANTICS.md, Variadic functions). lean-cc's program must
   print as gcc's. */
#include <stdarg.h>
int putchar(int);
static void put(long v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put(v / 10);
  putchar('0' + (int)(v % 10));
}
static long twice(int n, ...) {
  va_list ap, aq, ar;
  va_start(ap, n);
  long s = va_arg(ap, int);
  va_copy(aq, ap);
  long t = 0;
  for (int i = 1; i < n; i++) {
    s = s * 7 + va_arg(ap, int);
    t = t * 7 + va_arg(aq, int);
  }
  va_copy(ar, aq);
  va_copy(aq, ap);
  va_copy(ap, ap);
  s = s * 7 + va_arg(ap, long) + va_arg(ar, long) - va_arg(aq, long);
  va_end(ar);
  va_end(aq);
  va_end(ap);
  return s * 1000 + t;
}
static long mixed(int n, ...) {
  va_list ap, aq;
  va_start(ap, n);
  double a = va_arg(ap, double);
  va_copy(aq, ap);
  double b = va_arg(aq, double);
  double c = va_arg(ap, double);
  long d = va_arg(aq, long);
  va_end(aq);
  va_end(ap);
  return (long)(a * 4) + (long)(b * 4) * 100 + (long)(c * 4) * 10000 + d;
}
int main(void) {
  put(twice(3, 1, 2, 3, 40L));
  putchar('\n');
  put(twice(9, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10L, 11L));
  putchar('\n');
  put(mixed(1, 0.25, 1.5, 7L));
  putchar('\n');
  return 0;
}
