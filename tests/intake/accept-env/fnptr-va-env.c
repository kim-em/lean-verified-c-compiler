/* The foreign component of tests/intake/accept/fnptr-va-env.c (original
   work, Apache-2.0): variadic functions, compiled by gcc, that read their
   trailing arguments with va_arg (C17 7.16.1.1) as their first parameter
   describes them ('i' an int, 'l' a long, 'd' a double, 'p' a pointer
   to char, whose first character is read), and a function returning a
   pointer to one of them. No C library function is called. */
#include <stdarg.h>
static long fold(const char *fmt, va_list ap, long m, long k) {
  long r = 0;
  for (; *fmt; fmt++) {
    long v = 0;
    switch (*fmt) {
    case 'i': v = va_arg(ap, int); break;
    case 'l': v = va_arg(ap, long); break;
    case 'd': v = (long)(va_arg(ap, double) * 8); break;
    case 'p': v = *va_arg(ap, char *); break;
    }
    /* Reduced at each step, so that no evaluation overflows (6.5p5):
       r < 1000000007, m <= 31 and v small. */
    r = (r * m + v + k) % 1000000007;
  }
  return r;
}
long gsumA(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  long r = fold(fmt, ap, 31, 0);
  va_end(ap);
  return r;
}
long gsumB(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  long r = fold(fmt, ap, 7, 1);
  va_end(ap);
  return r;
}
long (*gpick(int i))(const char *, ...) { return i ? gsumB : gsumA; }
/* A named `double` before the `...`: the trailing doubles follow it in
   the vector registers. */
long gmix(double x, const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  long r = fold(fmt, ap, 10, 0) + (long)(x * 2);
  va_end(ap);
  return r;
}
long (*ggetmix(void))(double, const char *, ...) { return gmix; }
/* A `void` variadic function, with the calling shape of Quake's print
   (whose parameter is `char *`, not `const char *`): it records its
   arguments' fold, read back by glogged. */
static long logged;
void glog(const char *fmt, ...) {
  va_list ap;
  va_start(ap, fmt);
  logged = logged * 1000 + fold(fmt, ap, 13, 2);
  va_end(ap);
}
void (*ggetlog(void))(const char *, ...) { return glog; }
long glogged(void) { return logged; }
