/* Outside the slice (original work, Apache-2.0); #599 C2. A byte member
   access through a type-changing conversion to a member path, with a
   write unsequenced with it through a pointer: q designates g.i and the
   cast g.s (C17 6.7.2.1p16), distinct members, but the block's declared
   type is union U, not struct ne, so the semantics keeps the access's
   representation flag (C.MemberRepr's completeness limit) and would
   report a spurious conflict with the store. No member of a union is
   selected, so slice.union-unseq does not apply.
   expect: slice.pun-unseq */
struct ne { unsigned char type[4]; int kind; };
union U { int i; struct ne s; };
union U g;
void *p = &g;
int *q = (int *)&g;
int f(void) { return (*q = 1) + ((struct ne *)p)->type[0]; }
