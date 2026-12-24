/* Outside the slice (original work, Apache-2.0): a va_list with an
   initialiser beside a started one, though no va_arg reads it. C17 allows
   that initialiser (6.7.9); the slice refuses every initialiser of an
   automatic va_list all the same, a blanket policy (slice.va-list-init).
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
