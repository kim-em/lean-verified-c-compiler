/* Outside the slice (original work, Apache-2.0; decision 72): a call
   through a member of a structure W that has no twin, the member a
   pointer to a function taking `struct T *`, of a twinned T (a
   block-scope redeclaration). The twin refusal does not look into W's
   members; the member expression `w->m` has the member's type, and is
   refused there (slice.fnptr-twin).
   expect: slice.fnptr-twin */
struct T { int a; };
struct W { void (*m)(struct T *); };
void use(struct W *w, struct T *t) { w->m(t); }
void other(void) { struct T { long b; } u = {0}; (void)u.b; }
