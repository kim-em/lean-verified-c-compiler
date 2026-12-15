/* Outside the slice: a structure passed by value (the ABI step of the structures slice) (original work, Apache-2.0).
   expect: slice1.type */
struct s { int a; };
int f(struct s v) { return v.a; }
