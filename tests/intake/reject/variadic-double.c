/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function with a floating trailing argument (a float promoted to
   double, C17 6.5.2.2p7), refused by Slice.checkVaArgs (#868); the
   float parameter and its conversion are in the floats slice.
   expect: slice.type */
int printf(const char *, ...);
int f(const char *s, float x) { return printf(s, x); }
