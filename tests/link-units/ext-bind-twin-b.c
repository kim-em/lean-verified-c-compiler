/* With ext-bind-twin-a.c (the struct case of #1404 across units;
   original work, Apache-2.0): after ext-bind-twin-a.c's first call of
   `f`, a call through `get_f`'s pointer converted to a function type
   naming this unit's `struct S`, a twin of ext-bind-twin-a.c's that the
   link check does not find compatible with it. */
int printf(const char *, ...);
struct S { long b; };
int first(void);
int (*get_f(void))(void);
int main(void) {
  struct S t = {2};
  int r = first();
  r = r + ((int (*)(struct S *))get_f())(&t);
  printf("%d\n", r);
  return 0;
}
