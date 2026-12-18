/* Outside the profile: an atomic builtin whose value operand the
   frontend converts implicitly, discarding a qualifier (original work,
   Apache-2.0). In `__atomic_store_n(p, q, 0)` the frontend converts the
   `const int *` `q` to `int *`, with an implicit pointer-to-pointer
   conversion that removes `const`, before storing it through `p`. docs/TRUST.md's premise is that, in the driver's intake, only
   a comparison's operand makes such a conversion
   (`Red.convQualImplicit`); the frontend's profile rejects the atomic
   builtins, with no `_Atomic` declaration here.
   expect: profile.atomics (frontend) */
void f(int **p, const int *q) { __atomic_store_n(p, q, 0); }
