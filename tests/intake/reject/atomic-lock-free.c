/* Outside the slice (original work, Apache-2.0): an atomic builtin
   whose argument is a call. lean-c-frontend folds
   __atomic_is_lock_free(sizeof(int), p) to a constant and keeps an
   argument's evaluation where GCC does (kim-em/lean-c-frontend#147),
   but a folded query (constant size) evaluates a direct call argument
   in neither GCC 11.5 nor the frontend (a runtime-size query, or a call
   inside a comma operand, can be evaluated;
   VerifiedCC/C/SemTestsAtomicsFrontend.lean, frontend_lock_free_eval,
   pins this form's erasure), so the folded program loses the call of f, which C17 7.1.4p1 requires for
   the library's atomic_is_lock_free (the builtin stands in for the
   library form, whose <stdatomic.h> expansion folds the same way; for
   the builtin itself GCC drops the call too). The driver's frontend profile has
   no atomics (Driver/Frontend.lean, frontendProfile), so an error for
   the builtin is recorded during elaboration, before it is folded, and
   the driver rejects the elaboration's result: no folded program
   reaches the slice check (docs/C-SEMANTICS.md, *Atomics*, c17-69).
   expect: profile.atomics (frontend) */
int side;
int x;
int *f(void) { side = 1; return &x; }
int main(void) {
  int lock_free = __atomic_is_lock_free(sizeof(int), f());
  return lock_free + side; /* 2 with f's call; folded, 1 */
}
