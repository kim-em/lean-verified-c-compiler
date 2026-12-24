/* Outside the slice (original work, Apache-2.0): a va_list with an
   initialiser beside a started one, though no va_arg reads it: every
   initialiser of an automatic va_list is refused, C17 giving it none.
   expect: slice.va-list-init */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  va_list bq = {{0, 48, 0, 0}};
  va_start(ap, n);
  va_end(ap);
  return n;
}
int main(void) { return f(1, 2); }
