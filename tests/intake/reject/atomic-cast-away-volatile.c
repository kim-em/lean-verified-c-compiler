/* Outside the profile: an atomic access to a `volatile _Atomic` object
   through a pointer that drops `volatile` (original work, Apache-2.0).
   The C semantics does not judge an atomic operation's object by its
   bytes, as the nodes do not tell the operator on an `_Atomic` lvalue,
   undefined here by C17 6.7.3p6, from the generic function, which takes
   a `volatile A *` (7.17.7) (docs/C-SEMANTICS.md, *Atomics*); the
   frontend's profile rejects atomic types and operations.
   expect: profile.atomics (frontend) */
volatile _Atomic int v;
int f(void) { return *(_Atomic int *)(void *)&v; }
