/* In the first slice (original work, Apache-2.0): designators that put
   the initialiser list out of layout order, with a value after the first
   that names the object but only takes an address in it. The frontend
   evaluates that value into a temporary before the object's stores
   (lean-c-frontend 63fa194, hoistSelfReads); the address is the same in
   every order, so the list is accepted by both checks: the early
   evaluation by Slice.checkHoisted (Slice.Expr.hoistSafe recognises
   the address), and the list order by Slice.Expr.initPure (the
   temporary's read). A value there that reads or modifies the object
   is refused (tests/intake/reject/init-hoisted.c, init-hoisted-read.c). */
int putchar(int c);

struct S { int *x; int y; };

int main(void) {
  struct S s = {.y = 7, .x = &s.y};
  putchar('0' + *s.x);
  putchar('\n');
  return *s.x - 7;
}
