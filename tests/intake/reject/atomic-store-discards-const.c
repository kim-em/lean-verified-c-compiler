/* Outside the profile: an atomic builtin whose value operand the
   frontend converts implicitly, discarding a qualifier (original work,
   Apache-2.0). `__atomic_store_n(p, q, 0)` stores the `const int *` `q`
   into the `int *` `*p`, which the frontend's elaboration converts to
   `int *` with an implicit pointer-to-pointer conversion that removes
   `const`. docs/TRUST.md's premise is that, in the driver's intake, only
   a comparison's operand makes such a conversion
   (`Red.convQualImplicit`); the frontend's profile rejects the atomic
   builtins, with no `_Atomic` declaration here.
   expect: profile.atomics (frontend) */
void f(int **p, const int *q) { __atomic_store_n(p, q, 0); }
