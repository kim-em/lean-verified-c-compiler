/* In the first slice (original work, Apache-2.0): designators that put
   the initialiser list out of layout order, with a value after the first
   that names the object but only takes an address in it. The address
   reads nothing and is the same in every order (Slice.Expr.initPure),
   so the list is accepted. A value there that may read or modify the
   object, beside a zero step, is refused
   (tests/intake/reject/init-self-zero.c). */
int putchar(int c);

struct S { int *x; int y; };

int main(void) {
  struct S s = {.y = 7, .x = &s.y};
  putchar('0' + *s.x);
  putchar('\n');
  return *s.x - 7;
}
