/* Outside the slice (original work, Apache-2.0; decision 72): GCC's
   <stdatomic.h> expansion of atomic_load, a statement expression, in a
   compound assignment whose right operand writes the left one before
   it. The semantics does not settle that write before the compound's
   store, as an actual call would (C17 6.5.2.2p10); the driver's
   frontend profile refuses the expansion's __atomic_load during
   elaboration, before the slice check (docs/C-SEMANTICS.md, spurious
   undefined behaviour through <stdatomic.h>'s statement expressions).
   x is a plain int, which GCC's macro accepts, so that the one
   profile.atomics diagnostic in this file is the one at atomic_load's
   expansion (the header's own typedefs are reported in the header).
   expect: profile.atomics (frontend) */
#include <stdatomic.h>
int x;
int f(void) { int i = 0; i += (i = 1, atomic_load(&x)); return i; }
