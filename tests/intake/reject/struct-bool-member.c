/* Outside the slice for now: a _Bool member of a structure (original
   work, Apache-2.0).
   expect: slice.type */
struct s { _Bool b; int x; };
struct s g = { 1, 2 };
int f(void) { return g.x; }
