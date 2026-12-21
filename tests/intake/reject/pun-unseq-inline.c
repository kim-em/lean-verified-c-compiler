/* Outside the slice (original work, Apache-2.0); #599 C2. The inline
   form of pun-unseq-loaded.c: ((struct ne *)&g) designates g.s (C17
   6.7.2.1p16), whose block is declared union U, so the semantics keeps
   the flag and the unsequenced store through q would be a spurious
   conflict.
   expect: slice.pun-unseq */
struct ne { unsigned char type[4]; int kind; };
union U { int i; struct ne s; };
union U g;
int *q = (int *)&g;
int f(void) { return (*q = 1) + ((struct ne *)&g)->type[0]; }
