/* Outside the slice: a structure returned by value (the ABI step of the structures slice) (original work, Apache-2.0).
   expect: slice1.type */
struct s { int a; };
struct s f(void) { struct s v = { 1 }; return v; }
