/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function type without a prototype with a `double`
   argument to an old-style definition with a `double` parameter
   (fn-ptr F3e: pointer arguments only).
   expect: slice.call */
static void f(x) double x; { (void)x; }
int main(void) { void (*p)() = f; p(1.5); return 0; }
