/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): a call through a pointer to a
   function taking a pointer to a function (Slice.checkIndirectRigid).
   The check is by type alone: `g` only ever holds the unit's `apply`,
   but a pointer of its type may hold an environment function's address,
   whose definition may leave that parameter's parameters open
   (`int (*)()`, C17 6.7.6.3p15).
   expect: slice.call */
static int dbl(int x) { return 2 * x; }
static int apply(int (*f)(int), int x) { return f(x); }
static int hof(int (*g)(int (*)(int), int), int x) { return g(dbl, x); }
int main(void) { return hof(apply, 4) - 8; }
