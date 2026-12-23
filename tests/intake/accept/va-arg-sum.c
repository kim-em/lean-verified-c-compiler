/* Original work, Apache-2.0. va_arg in a variadic definition
   (varargs-defs PR 2): sum reads its arguments in turn, INTEGER and SSE
   ones (int, long, unsigned, a pointer, double), from the registers
   and, past six INTEGER ones, the overflow area (psABI 3.5.7;
   docs/C-SEMANTICS.md, Variadic functions). lean-cc's program must
   print as gcc's. */
#include <stdarg.h>
int putchar(int);
static void put(long v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put(v / 10);
  putchar('0' + (int)(v % 10));
}
static long sum(int n, ...) {
  va_list ap;
  va_start(ap, n);
  long s = 0;
  for (int i = 0; i < n; i++) {
    s = s * 3 + va_arg(ap, int);
    s = s * 3 + va_arg(ap, long);
  }
  unsigned u = va_arg(ap, unsigned);
  const char *c = va_arg(ap, char *); /* the arguments are char * (C17 6.4.5p6) */
  double d = va_arg(ap, double);
  va_end(ap);
  return s + (long)u + *c + (long)(d * 4);
}
int main(void) {
  put(sum(4, 1, 2L, -3, 4L, 5, -6L, 7, 8L, 4000000000u, "A", 2.5));
  putchar('\n');
  put(sum(1, 9, 10L, 3u, "B", -0.25));
  putchar('\n');
  put(sum(0, 0u, "C", 1.0, 2.0));
  putchar('\n');
  return 0;
}
