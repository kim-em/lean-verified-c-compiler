/* The foreign component of tests/intake/accept/fnptr-env.c (original
   work, Apache-2.0): functions taking, returning and receiving as
   variadic arguments pointers to functions, which they call, and calling
   back a function of the unit with one. */
#include <stdarg.h>
typedef int (*callback)(int);
int fapply(int (*f)(int), int x) { return f(x); }
int fvia(int (*g)(int (*)(int), int), int (*f)(int), int x) { return g(f, x); }
int fsumv(int n, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, n);
  while (n--) {
    callback f = va_arg(ap, callback);
    s += f(va_arg(ap, int));
  }
  va_end(ap);
  return s;
}
int (*fkeep(int (*f)(int)))(int) { return f; }
int fdec(int x) { return x - 1; }
int fpick(int (*(*pick)(int))(int), int k, int x) { return pick(k)(x); }
