/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function passing seven arguments; the slice passes at most six, all in
   registers (Slice.checkVaArgs, Slice.maxCallArgs).
   expect: slice.call */
int printf(const char *, ...);
int f(const char *s) { return printf(s, 1, 2, 3, 4, 5, 6); }
