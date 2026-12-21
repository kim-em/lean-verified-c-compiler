/* Outside the slice (original work, Apache-2.0); #599 C2. A store at the
   root to a byte member reached through a type-changing conversion, with a write through a pointer in the right
   operand: the root store is sequenced after its operands' value
   computations (C17 6.5.16p3, 6.5.16.2p3), but the semantics checks it
   against their unsettled writes (WriteClash), and the byte keeps its
   representation flag (the block is a union U), so the nested write is
   refused beside it. The compound assignment is pun-unseq-compound.c.
   expect: slice.pun-unseq */
struct ne { unsigned char type[4]; int kind; };
union U { int i; struct ne s; };
union U g;
void *p = &g;
int *q = (int *)&g;
void f(void) { ((struct ne *)p)->type[0] = (*q = 1); }
