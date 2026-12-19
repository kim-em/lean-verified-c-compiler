/* Outside the slice (original work, Apache-2.0): a pointer subtraction
   whose operands point to a structure outside the slice's layouts (a
   const member). C17 6.5.6p3 admits any complete object type, so the
   subtraction is defined for two pointers into one array of `struct S`
   (6.5.6p9); the intake refuses it as pointer arithmetic on such a
   pointer (`Slice.checkPtrComp`), at each operand, because the
   arithmetic uses the structure's size.
   expect: slice.type */
struct S { const int n; };
long f(struct S *p, struct S *q) { return p - q; }
