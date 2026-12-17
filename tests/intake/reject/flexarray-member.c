/* Outside the slice (original work, Apache-2.0; decision 72): a
   flexible array member selected through a pointer, with no object of
   the structure in this unit, so only the member check sees it
   (Slice.checkMember; docs/C-SEMANTICS.md, the decay of an empty
   flexible array member, issue #300).
   expect: slice.member */
struct S { int n; int r[]; };
int f(struct S *p) { int *q = p->r; return q != 0; }
