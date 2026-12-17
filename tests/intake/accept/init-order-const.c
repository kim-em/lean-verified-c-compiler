/* In the first slice (original work, Apache-2.0): designators that put
   the initialiser list out of layout order, every value reading no object
   and having no side effect (constants and an address), so the list
   order (C17 6.7.9p19) and the layout order give the same object. With a
   value that has a side effect or reads an object such a list is refused
   (tests/intake/reject/init-order.c). */
int putchar(int c);

struct P { int x, y; };

int main(void) {
  int x = 3;
  int a[3] = {[2] = 3, [0] = 1, [1] = 2 * 4};
  struct P p = {.y = 5, .x = 6};
  int *q[2] = {[1] = &x, [0] = 0};
  putchar('0' + a[0]);
  putchar('0' + a[1]);
  putchar('0' + a[2]);
  putchar('0' + p.x);
  putchar('0' + p.y);
  putchar('0' + *q[1]);
  putchar('\n');
  return (q[0] == 0) - 1 + a[0] - 1;
}
