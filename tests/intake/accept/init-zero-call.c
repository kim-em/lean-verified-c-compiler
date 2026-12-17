/* In the first slice (original work, Apache-2.0): initialisers with side
   effects or reads, and zero steps for the elements and members left out,
   where no value names the object being initialised, so none can reach it
   (Slice.checkInitOrder) and the zero steps' place in the list does not
   matter. A value with a side effect that names the object, with a zero
   or string step, is refused (tests/intake/reject/init-order-empty.c). */
int putchar(int c);

struct S { int m, n; };

static int k;
static int next(void) { return ++k; }

int main(void) {
  int n = 4;
  int a[4] = {next()};
  struct S s = {.n = n};
  putchar('0' + a[0]);
  putchar('0' + a[1] + a[3]);
  putchar('0' + s.m);
  putchar('0' + s.n);
  putchar('\n');
  return a[0] - 1 + s.m;
}
