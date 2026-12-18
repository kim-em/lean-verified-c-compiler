/* Outside the profile: the generic function `atomic_load` on a
   `volatile _Atomic` object through a pointer that drops `volatile`
   (original work, Apache-2.0). The generic function takes a
   `volatile A *` (7.17.7), so the call accesses `v` through a volatile
   lvalue: defined, and a volatile access. The C semantics cannot tell
   the call from the operator on an `_Atomic` lvalue and gives both a
   non-volatile atomic step with no volatile event, less defined than
   C17 for the call (docs/C-SEMANTICS.md, *Atomics*); the frontend's
   profile rejects atomic types and operations.
   expect: profile.atomics (frontend) */
#include <stdatomic.h>
volatile _Atomic int v;
int f(void) { return atomic_load((_Atomic int *)(void *)&v); }
