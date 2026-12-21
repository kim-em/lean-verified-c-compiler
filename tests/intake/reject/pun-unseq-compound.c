/* Outside the slice (original work, Apache-2.0); #599 C2. A compound
   assignment at the root to a byte member reached through a
   type-changing conversion, with a write through a pointer in the right
   operand: the store is sequenced after the operands' value
   computations (C17 6.5.16.2p3), but the semantics checks the left
   operand's read against the right operand's accesses
   (CompoundNoConflict) and the store against their unsettled writes
   (WriteClash), and the byte keeps its representation flag (the block is
   a union U), so the nested write is refused beside it. The simple
   assignment is pun-unseq-root.c.
   expect: slice.pun-unseq */
struct ne { unsigned char type[4]; int kind; };
union U { int i; struct ne s; };
union U g;
void *p = &g;
int *q = (int *)&g;
void h(void) { ((struct ne *)p)->type[0] += (*q = 1); }
