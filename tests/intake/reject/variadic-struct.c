/* Outside the slice (original work, Apache-2.0): a call of a variadic
   function with a structure as a trailing argument (C.VarAggs: the
   structure's class is not a scalar one, and structures as values are a
   later slice).
   expect: slice.type */
struct pt { int x, y; };
int printf(const char *, ...);
int f(const char *s, struct pt *p) { return printf(s, *p); }
