/* Original work, Apache-2.0. The bytes of a va_list read after va_end
   (#1378; docs/C-SEMANTICS.md, Variadic functions, row c17-1378-1): the
   semantics' va_end keeps them, as GCC's no-op va_end does, and the
   member read of their copy, an unsigned int (the first field of the
   System V x86-64 layout, psABI 3.5.7), gives the gp_offset va_start
   wrote, 8 past the one named INTEGER parameter. C17 lets va_end make
   ap unusable as a va_list (7.16.1.3p2) and leaves what its bytes then
   hold unstated; keeping them is more defined. main also prints
   sizeof of the va_list object ap, 24 (psABI 3.5.7), which f saves in
   sz. lean-cc's program must print as
   gcc's. */
int putchar(int);
#include <stdarg.h>
static int sz;
static int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  va_end(ap);
  va_list copy;
  __builtin_memcpy(copy, ap, sizeof ap);
  sz = (int)sizeof ap;
  return (int)copy[0].gp_offset;
}
int main(void) {
  int r = f(1, 2);
  putchar('0' + r);
  putchar('\n');
  putchar('0' + sz / 10);
  putchar('0' + sz % 10);
  putchar('\n');
  return 0;
}
