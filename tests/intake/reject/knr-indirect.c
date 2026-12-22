/* Outside the slice (original work, Apache-2.0): a call through a pointer to a function type without a prototype with an `int` argument (since fn-ptr F3e such a call takes only pointers to object types or to `void` as arguments; #1341).
   expect: slice.call */
static int f(a) int a; { return a; }
int main(void) { int (*p)() = f; return p(0); }
