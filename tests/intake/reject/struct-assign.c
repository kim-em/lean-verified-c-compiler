/* Outside the slice: the assignment of a structure holding a union
   (Slice.copyTyOk refuses unions at any depth, a slice restriction: a
   union's bytes outside the member last stored take unspecified values
   on a member store, C17 6.2.6.1p7, which the copy does not model)
   (original work, Apache-2.0).
   expect: slice.type */
union v { int i; char c; };
struct s { char c; union v u; } x, y;
void f(void) { x = y; }
