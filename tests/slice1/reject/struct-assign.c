/* Outside the slice: the assignment of a structure, a copy (a later step of the structures slice) (original work, Apache-2.0).
   expect: slice1.type */
struct s { int a; } x, y;
void f(void) { x = y; }
