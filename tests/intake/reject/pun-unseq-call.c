/* Outside the slice (original work, Apache-2.0); #599 C2. A write
   through a pointer in one argument of a call, beside a byte member
   access through a type-changing conversion in another: the arguments'
   evaluations are unsequenced (C17 6.5.2.2p10, 6.5p2), so
   slice.pun-unseq refuses them as for operands of an operator.
   expect: slice.pun-unseq */
struct ne { int kind; unsigned char type[4]; };
union U { int i; struct ne s; };
union U g;
void *p = &g;
int *q = (int *)&g;
int k(int x, int y) { return x + y; }
int f(void) { return k(*q = 1, ((struct ne *)p)->type[0]); }
