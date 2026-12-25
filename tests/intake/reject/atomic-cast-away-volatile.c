/* Outside the profile: an atomic access to a `volatile _Atomic` object
   through a pointer that drops `volatile` (original work, Apache-2.0).
   Undefined by C17 6.7.3p7 (N1570's p6); the C semantics makes the
   value-form load, whose bytes hit a volatile bit, a volatile access
   with its event, more defined (docs/C-SEMANTICS.md, *Atomics*, *Hits*);
   the frontend's profile rejects atomic types and operations.
   expect: profile.atomics (frontend) */
volatile _Atomic int v;
int f(void) { return *(_Atomic int *)(void *)&v; }
