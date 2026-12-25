/* Outside the slice: a volatile structure with an initialiser. The
   semantics makes its scalar members' stores and zeroing volatile writes
   with events (inherited volatility), but a volatile structure's
   structure and union members have no store rule and are zeroed by one
   plain write (issue #289; original work, Apache-2.0; decision 72).
   Refused as an automatic object with a volatile part and by its
   initialiser (Slice.checkLocal, Slice.compInitStep; c-2c).
   expect: slice.volatile */
struct S { int a; int b; };
int main(void) { volatile struct S s = {1}; return 0; }
