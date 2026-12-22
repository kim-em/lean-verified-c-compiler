/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function type without a prototype with an `int` argument.
   C17 6.5.2.2p6 defines it for an `unsigned int` parameter of an
   old-style definition when the value is representable in both, which
   the lowering does not yet follow, so every integer argument is refused
   there (fn-ptr F3e: pointer arguments only).
   expect: slice.call */
static void f(int x) { (void)x; }
int main(void) { void (*p)() = f; p(1); return 0; }
