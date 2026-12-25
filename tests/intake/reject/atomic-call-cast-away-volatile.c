/* Outside the profile: the generic function `atomic_load` on a
   `volatile _Atomic` object through a pointer that drops `volatile`
   (original work, Apache-2.0). The generic function takes a
   `volatile A *` (7.17.7), so the call accesses `v` through a volatile
   lvalue: defined, and a volatile access. A value-form node of it
   would be one in the C semantics too (a hit, docs/C-SEMANTICS.md,
   *Atomics*, *Hits*), but GCC 11's `<stdatomic.h>` expands this call to
   the buffer form `__atomic_load`, which has no rule (*Buffer and
   write-back forms*); the frontend's profile rejects atomic types and
   operations.
   expect: profile.atomics (frontend) */
#include <stdatomic.h>
volatile _Atomic int v;
int f(void) { return atomic_load((_Atomic int *)(void *)&v); }
