/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function with a floating trailing argument (a float promoted to
   double, C17 6.5.2.2p7); floating types are a later slice
   (Slice.checkVaArgs, and the conversion itself).
   expect: slice.type */
int printf(const char *, ...);
int f(const char *s, float x) { return printf(s, x); }
