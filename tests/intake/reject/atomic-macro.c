/* Outside the slice (original work, Apache-2.0; decision 72): GCC's
   <stdatomic.h> expansion of atomic_load, a statement expression, in a
   compound assignment whose right operand writes the left one before
   it. The semantics does not sequence the write before the compound's
   read, as an actual call would (C17 6.5.2.2p10); the driver's frontend
   profile refuses the header and the builtin during elaboration, before
   the slice check (docs/C-SEMANTICS.md, spurious undefined behaviour
   through <stdatomic.h>'s statement expressions).
   expect: profile.atomics (frontend) */
#include <stdatomic.h>
_Atomic int x;
int f(void) { int i = 0; i += (i = 1, atomic_load(&x)); return i; }
