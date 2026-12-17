/* Outside the slice (original work, Apache-2.0; a coverage
   restriction, the buffer form being stuck): GCC's
   <stdatomic.h> expansion of atomic_load, a statement expression, in a
   compound assignment whose right operand writes the left one before
   it. Around a value-form node the semantics does not settle that
   write before the compound's read, as an actual call would (C17
   6.5.2.2p10, 6.5.16.2p3); here the expansion's __atomic_load is the buffer form,
   which has no rule yet, so the program is stuck before that point; the driver's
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
