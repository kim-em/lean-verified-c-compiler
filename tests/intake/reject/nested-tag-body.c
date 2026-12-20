/* Outside the slice (original work, Apache-2.0): a tag body in the
   operands of an atomic builtin, which the frontend still declares out of
   source order (lean-c-frontend#361, a stopgap of its #347): the memory
   order would read the enumeration's `M` before the value's body declares
   it. The driver's frontend profile refuses it (class nested-tag-body),
   as it refuses the atomic operation itself (class atomics).
   expect: profile.nested-tag-body (frontend) */
enum { M = __ATOMIC_RELAXED };
int x;
int main(void) { __atomic_fetch_add(&x, (enum { M = __ATOMIC_SEQ_CST }){1}, M); return M; }
