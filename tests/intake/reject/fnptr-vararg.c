/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   pointer to a function passed as a variadic argument.
   expect: slice.type */
int printf(const char *fmt, ...);
static int inc(int x) { return x + 1; }
int main(void) { int (*f)(int) = inc; printf("%p\n", f); return 0; }
