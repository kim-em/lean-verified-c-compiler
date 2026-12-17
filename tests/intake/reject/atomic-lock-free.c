/* Outside the slice (original work, Apache-2.0): an atomic builtin
   whose argument has a side effect. lean-c-frontend folds
   __atomic_is_lock_free(sizeof(int), p) to a constant and drops the
   argument's evaluation (kim-em/lean-c-frontend#147), so the folded
   program would lose the call of f, which 7.1.4p1 evaluates. The
   driver's frontend profile has no atomics (Driver/Frontend.lean,
   frontendProfile), so the builtin is refused before elaboration and
   no folded program reaches the slice check (docs/C-SEMANTICS.md,
   *Atomics*, c17-69).
   expect: profile.atomics (frontend) */
int side;
int x;
int *f(void) { side = 1; return &x; }
int main(void) { return __atomic_is_lock_free(sizeof(int), (f(), (void *)0)) + side; }
