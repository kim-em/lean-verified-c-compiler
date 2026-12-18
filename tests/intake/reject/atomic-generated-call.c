/* Outside the slice (original work, Apache-2.0): an atomic load whose
   order is known only at run time, which lean-c-frontend lowers to a
   call of libatomic's generic __atomic_load that it flags as generated
   (ExprNode.call's generated, kim-em/lean-c-frontend#228). The slice
   check refuses the flagged call (slice.atomic, ExprNode.forbidden?):
   the generic helpers' contracts are not yet the semantics'
   (docs/design/CONCURRENCY.md, 2.6). The driver's frontend profile has
   no atomics (Driver/Frontend.lean, frontendProfile), so the driver
   refuses the builtin during elaboration, before the slice check;
   tests/lean/IntakeTests.lean checks the slice's own refusal of the
   unprofiled tree, and VerifiedCC/IR/Lc/LowerTests.lean (checkSlice)
   that this file's tree is refused.
   expect: profile.atomics (frontend) */
int x;
int f(int order) { return __atomic_load_n(&x, order); }
