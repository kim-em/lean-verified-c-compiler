/* Outside the slice (original work, Apache-2.0; decision 72): a
   flexible array member selected through a pointer, with no declared
   object of the structure in this unit, which isolates the member check
   from the object check (the decay and the incomplete array type are
   refused too, slice.conv and slice.type; the driver asserts
   slice.member)
   (Slice.checkMember; docs/C-SEMANTICS.md, the decay of an empty
   flexible array member, issue #300).
   expect: slice.member */
struct S { int n; int r[]; };
int f(struct S *p) { int *q = p->r; return q != 0; }
