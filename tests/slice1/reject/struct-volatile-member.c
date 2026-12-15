/* Outside the slice: a structure with a volatile member, though only
   its other member is stored (original work, Apache-2.0).
   expect: slice1.type */
struct s { volatile int v; int x; };
int f(void) { struct s l = { .x = 2 }; return l.x; }
