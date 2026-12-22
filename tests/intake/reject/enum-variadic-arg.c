/* Outside the slice (original work, Apache-2.0): an argument of
   enumerated type to a variadic function. An enumerated type has no
   variadic class (C.vaClass, SemTestsVarargs.enum_va_paths), so until
   enums have one (docs/design/ENUMS.md, E5) the intake refuses the call:
   today at the argument's default promotion.
   expect: slice.conv */
enum e { A, B };
int f(int n, ...);
int g(void) { enum e x = B; return f(1, x); }
