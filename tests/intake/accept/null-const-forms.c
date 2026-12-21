/* In the slice (original work, Apache-2.0); issue #1121. The null
   pointer constants `0` and `(void *)0`, a conditional with `(void *)0`
   as an operand (of type `int *`, C17 6.5.15p6), and `(void *)(char *)0`,
   a null pointer converted to `int *` as a pointer, stay admitted next
   to the refusal of `(void *)(void *)0`'s conversion (Slice.checkConv).
   A static initialiser's conditional without pointer arithmetic on it,
   `1 ? a : 0`, stays admitted next to the refusal of that arithmetic
   (Slice.checkStaticInit), and next to the driver's of a pointer
   conditional with a `void` spelling (driver.null-cond-float). */
int a[4];
int argc = 1;
static int *s = 1 ? a : 0;
int main(void) {
  int *p = 0;
  int *q = (void *)0;
  int *n = (void *)(char *)0;
  int *c = argc ? a : (void *)0;
  int *d = argc ? &a[1] : (void *)0;
  return !(p == 0 && q == 0 && n == 0 && c == a && d - c == 1 && s == a);
}
