/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function with a long double trailing argument (no promotion changes
   it, C17 6.5.2.2p7), refused by Slice.checkVaArgs; a double one is in
   since #868 (tests/intake/accept-libc/printf-double.c).
   expect: slice.type */
int printf(const char *, ...);
int f(const char *s, double x) { return printf(s, (long double)x); }
