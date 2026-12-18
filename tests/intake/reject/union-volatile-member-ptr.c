/* Outside the slice: a member of a union with a volatile member, through
   a pointer to the union (original work, Apache-2.0). As
   union-volatile-member.c, with the union not an object of the unit.
   expect: slice.member */
union uv { volatile int v; int i; };
void f(union uv *u) { int *p = &u->i; *p = 1; }
