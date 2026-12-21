/* The foreign component of tests/intake/accept/fnptr-env.c (original
   work, Apache-2.0): functions taking, returning and receiving as
   variadic arguments pointers to functions, which they call, and calling
   back a function of the unit with one. */
#include <stdarg.h>
typedef int (*callback)(int);
/* In a helper that would otherwise return its callback's result
   directly, a store after the call keeps gcc from making it a sibling
   call (a tail jump, outside the ordinary call-in boundary,
   docs/design/CODE-MODELS.md): the callback returns here. (fsumv's
   accumulation and loop already keep work after its calls.) */
volatile int fenv_seen;
int fapply(int (*f)(int), int x) { int r = f(x); fenv_seen = r; return r; }
int fvia(int (*g)(int (*)(int), int), int (*f)(int), int x) { int r = g(f, x); fenv_seen = r; return r; }
int fsumv(int n, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, n);
  while (n--) {
    callback f = va_arg(ap, callback);
    s = 7 * s + f(va_arg(ap, int)); /* order-sensitive */
  }
  va_end(ap);
  return s;
}
/* Reads n ints, then a callback, the last of 22 arguments, and calls it
   on their sum. */
int flast22(int n, ...) {
  va_list ap;
  int s = 0;
  va_start(ap, n);
  for (int i = 0; i < n; i++) s += va_arg(ap, int);
  callback f = va_arg(ap, callback);
  va_end(ap);
  int r = f(s);
  fenv_seen = r;
  return r;
}
int (*fkeep(int (*f)(int)))(int) { return f; }
int fdec(int x) { return x - 1; }
int (*fgetdec(void))(int) { return fdec; }
/* A function pointer as the seventh INTEGER argument, on the stack, of
   a call of a function of the unit. */
int fcall7(int (*h)(int, int, int, int, int, int, int (*)(int))) { int r = h(1, 2, 3, 4, 5, 6, fdec); fenv_seen = r; return r; }
int fpick(int (*(*pick)(int))(int), int k, int x) { int r = pick(k)(x); fenv_seen = r; return r; }
/* A null pointer passed to a function of the unit. */
int fnull(int (*g)(int (*)(int))) { int r = g(0); fenv_seen = r; return r; }
