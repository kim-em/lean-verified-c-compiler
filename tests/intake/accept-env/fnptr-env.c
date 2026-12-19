/* The foreign component of tests/intake/accept/fnptr-env.c (original
   work, Apache-2.0): functions taking, returning and receiving as
   variadic arguments pointers to functions, which they call. */
#include <stdarg.h>
int fapply(int (*f)(int), int x) { return f(x); }
int fsumv(int n, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, n);
  while (n--) {
    int (*f)(int) = va_arg(ap, int (*)(int));
    s += f(va_arg(ap, int));
  }
  va_end(ap);
  return s;
}
int (*fkeep(int (*f)(int)))(int) { return f; }
int fdec(int x) { return x - 1; }
