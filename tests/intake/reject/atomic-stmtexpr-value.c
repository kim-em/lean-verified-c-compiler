/* Outside the slice (original work, Apache-2.0; decision 72): a
   statement expression around the value form of an atomic load, in a
   compound assignment whose right operand writes the left one before
   it. The semantics does not settle that write before the compound's
   read, as an actual call would (C17 6.5.2.2p10, 6.5.16.2p3), so the
   update is undefined here (docs/C-SEMANTICS.md, spurious undefined
   behaviour through <stdatomic.h>'s statement expressions). The
   driver's frontend profile refuses __atomic_load_n during
   elaboration; without it, the slice refuses the statement expression
   (slice.expr) and does not look inside it: tests/lean/IntakeTests.lean.
   expect: profile.atomics (frontend) */
int x;
int f(void) { int i = 0; i += (i = 1, ({ __atomic_load_n(&x, 5); })); return i; }
