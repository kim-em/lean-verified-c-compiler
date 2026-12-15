/* Outside the slice: a bit-field member access (original work, Apache-2.0).
   expect: slice1.expr */
struct s { int a : 3; int b; } g;
int f(void) { return g.a; }
