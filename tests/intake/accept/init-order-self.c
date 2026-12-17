/* In the first slice (original work, Apache-2.0): an initialiser whose
   value writes a later element of the object it initialises, in list
   order with no designators and no zero step. C17 6.7.9p19 initialises
   a[0] (after the comma's write of 9 into a[1]) and then a[1] = 2, which
   overwrites it; the steps are in that order, so a[1] == 2. */
int putchar(int c);

int main(void) {
  int a[2] = {(a[1] = 9, 1), 2};
  putchar('0' + a[0]);
  putchar('0' + a[1]);
  putchar('\n');
  return a[1] - 2;
}
