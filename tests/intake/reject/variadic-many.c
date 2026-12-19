/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function passing 23 arguments; the slice passes at most 22, six in
   registers and 16 on the stack, in the outgoing argument area
   (Slice.checkVaArgs, Slice.maxCallArgs; docs/design/ABI-MATCH.md 4).
   expect: slice.call */
int printf(const char *, ...);
int f(const char *s) { return printf(s, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22); }
