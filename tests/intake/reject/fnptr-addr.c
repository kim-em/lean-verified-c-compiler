/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): the
   address of a function taken with '&' (a function designator decays to
   its address without it, which the slice takes).
   expect: slice.expr */
static int inc(int x) { return x + 1; }
int main(void) { int (*f)(int) = &inc; return f(0) - 1; }
