/* With twin-get.c (fn-ptr F3b-ii, slice.fnptr-twin across units;
   original work, Apache-2.0): a call through `get_f`'s pointer converted
   to a function type naming this unit's `struct S`, a twin of
   twin-get.c's that the link check does not find compatible with it. */
int printf(const char *, ...);
struct S { long b; };
int (*get_f(void))(void);
int main(void) {
  int r = ((int (*)(struct S *))get_f())(0);
  printf("%d\n", r);
  return 0;
}
