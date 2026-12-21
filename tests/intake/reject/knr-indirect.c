/* Outside the slice (original work, Apache-2.0): a call through a pointer to a function type without a prototype (not a direct call).
   expect: slice.call */
static int f(a) int a; { return a; }
int main(void) { int (*p)() = f; return p(0); }
