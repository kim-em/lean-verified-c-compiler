/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): an
   assignment to a structure member of type pointer to a function.
   expect: slice.member */
struct ops { int (*f)(int); int k; };
static int inc(int x) { return x + 1; }
int main(void) { struct ops o = {0}; o.f = inc; return o.k; }
