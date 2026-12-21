/* Outside the slice (original work, Apache-2.0); #599 C2, Codex round 1
   P1. A byte member reached through two member steps of a type-changing
   conversion, ((struct S *)&g)->t.c, with a write through a pointer
   unsequenced with it: the conversion's member path is admitted at the
   struct T operand ->t (Slice.memberPun), which is not a byte, and the
   member .c is not checked again, so the access counts for
   slice.pun-unseq at ->t (Slice.pun2). q designates g.i and the cast
   g.s (C17 6.7.2.1p16), distinct members, but the block's declared type
   is union U, so the semantics keeps the byte's representation flag and
   would report a spurious conflict. The loaded-pointer spelling too.
   expect: slice.pun-unseq */
struct T { unsigned char c; };
struct S { struct T t; };
union U { int i; struct S s; };
union U g;
void *p = &g;
int *q = (int *)&g;
int f(void) { return (*q = 1) + ((struct S *)&g)->t.c; }
int h(void) { return (*q = 1) + ((struct S *)p)->t.c; }
