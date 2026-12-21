/* Outside the slice (original work, Apache-2.0): a static initialiser
   storing a pointer to a variadic function, a function type outside the
   slice, into a member of a structure nested in another
   (Slice.StaticInit.fnMember).
   expect: slice.init */
int vinc(int x, ...);
struct ops { int (*f)(int, ...); };
struct outer { int k; struct ops o; };
static struct outer x = { 1, { vinc } };
int main(void) { return x.k - 1; }
