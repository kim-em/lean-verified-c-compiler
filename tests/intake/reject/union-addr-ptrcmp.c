/* Outside the slice (original work, Apache-2.0): a comparison of
   pointers made from union members' addresses by pointer arithmetic.
   u.a.x + 2 and u.b.y + 1 point one past the ends of two distinct
   arrays (members of distinct members of the union, 6.2.5p20) that end
   at the same address. The semantics compares two pointers into one
   block by their offsets (Mem.PtrEq), so it makes them equal, where
   C17 6.5.9p6 lists no case that makes them so: the comparison could
   steer the program where C17 does not (docs/C-SEMANTICS.md, Pointer
   equality across union members; #1506; decision 72).
   expect: slice.union-addr */
struct A { int x[2]; };
struct B { int pad; int y[1]; };
union U { struct A a; struct B b; } u;
int main(void) {
  return u.a.x + 2 == u.b.y + 1;
}
