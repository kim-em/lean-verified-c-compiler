/* Outside the slice: the assignment of a structure with a padding byte
   (its padding takes unspecified values, C17 6.2.6.1p6, which the copy
   does not model) (original work, Apache-2.0).
   expect: slice.type */
struct s { char c; int a; } x, y;
void f(void) { x = y; }
