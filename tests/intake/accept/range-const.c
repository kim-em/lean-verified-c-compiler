/* In the first slice (original work, Apache-2.0): GNU range designators
   whose values read no object, a constant expression and an address,
   stored once per element of the range, with a later designator
   overriding one element, and a range of structure members. A range
   whose value reads an object is refused (tests/intake/reject/range-read.c). */
int putchar(int c);

struct P { int x, y; };

int main(void) {
  int x = 5;
  int a[6] = {[0 ... 4] = 2 * 3 + 1, [2] = 9};
  int *q[3] = {[0 ... 2] = &x};
  struct P p[3] = {[0 ... 2].y = 4, [1].x = 2};
  int s = 0;
  for (int k = 0; k < 6; k++) s += a[k];
  *q[1] += 1;
  putchar('0' + a[1]);
  putchar('0' + a[2]);
  putchar('0' + a[5]);
  putchar('0' + *q[2]);
  putchar('0' + p[2].y + p[1].x);
  putchar('\n');
  return s + (q[0] == q[2]);
}
