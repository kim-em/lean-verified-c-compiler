/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   static initialiser storing a pointer to a function into a member of a
   structure nested in another (Slice.StaticInit.fnMember).
   expect: slice.init */
struct ops { int (*f)(int); };
struct outer { int k; struct ops o; };
static int inc(int x) { return x + 1; }
static struct outer x = { 1, { inc } };
int main(void) { return x.k - 1; }
