/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   structure member of type pointer to a function.
   expect: slice.type */
struct ops { int (*f)(int); };
static int inc(int x) { return x + 1; }
static struct ops o = {inc};
int main(void) { return o.f(1) == 2 ? 0 : 1; }
