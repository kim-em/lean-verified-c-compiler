/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   parameter of type pointer to a function, as qsort's comparator.
   expect: slice.type */
static int inc(int x) { return x + 1; }
static int apply(int (*f)(int), int x) { return f(x); }
int main(void) { return apply(inc, 1) == 2 ? 0 : 1; }
