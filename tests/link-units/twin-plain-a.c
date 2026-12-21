/* Control (fn-ptr F3b-ii; original work, Apache-2.0): a `struct S` that
   twin-plain-b.c defines otherwise, with no function type naming it, so
   the two units link. */
struct S { int a; };
struct S sa = { 1 };
int geta(void) { return sa.a; }
