/* Outside the slice (original work, Apache-2.0): an argument of
   enumerated type to a variadic function. The frontend promotes it
   (C17 6.5.2.2p7, to unsigned int here), and the intake refuses that
   promotion of an enumerated type, at the argument. Separately, an
   enumerated type has no variadic class (C.vaClass,
   SemTestsVarargs.enum_va_paths); E3 keeps refusing such an argument
   at the call until E5 lays it out (docs/design/ENUMS.md).
   expect: slice.conv */
enum e { A, B };
int f(int n, ...);
int g(void) { enum e x = B; return f(1, x); }
