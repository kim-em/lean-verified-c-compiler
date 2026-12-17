/* Outside the slice (original work, Apache-2.0): an atomic builtin
   whose argument is a call. lean-c-frontend folds
   __atomic_is_lock_free(sizeof(int), p) to a constant and keeps an
   argument's evaluation where GCC does (kim-em/lean-c-frontend#147),
   but neither GCC nor the frontend evaluates a call argument, so the
   folded program loses the call of f, which C17 7.1.4p1 requires for
   the library's atomic_is_lock_free. The driver's frontend profile has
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
