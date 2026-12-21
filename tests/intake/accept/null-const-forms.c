/* In the slice (original work, Apache-2.0); issue #1121. The null
   pointer constants `0` and `(void *)0`, a conditional with `(void *)0`
   as an operand (of type `int *`, C17 6.5.15p6), `(void *)(char *)0`, a
   null pointer converted to `int *` as a pointer, and a static
   initialiser's conditional `1 ? a : 0`, beside the forms with
   `(void *)(void *)0`, no null pointer constant (6.3.2.3p3), in
   tests/intake/reject/null-nonconst-*.c and driver-accept/. */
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
