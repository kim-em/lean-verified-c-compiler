/* Outside the slice: a local structure initialised from a structure value, a copy (original work, Apache-2.0).
   expect: slice1.type */
struct s { int a; } g;
void f(void) { struct s l = g; }
