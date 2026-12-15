/* Outside the slice: an automatic object holding a union without an
   initialiser (original work, Apache-2.0).
   expect: slice1.init */
union u { int i; char c; };
int f(void) { union u v; v.c = 1; return v.c; }
