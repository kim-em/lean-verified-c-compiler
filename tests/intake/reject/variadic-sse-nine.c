/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function passing nine arguments of class SSE, the ninth of which the
   psABI would pass on the stack (3.2.3); the slice passes at most eight,
   all in %xmm0-%xmm7 (Slice.checkVaArgs, maxSseArgs; #868).
   expect: slice.call */
int printf(const char *, ...);
int f(const char *s, double x) { return printf(s, x, x, x, x, x, x, x, x, x); }
