/* Outside the slice (original work, Apache-2.0): the control for
   accept/fnptr-union-decay.c. A dereference of an object pointer is an
   access that may overlap the union write, so the full expression is
   refused as before.
   expect: slice.union-unseq */
static union { int i; unsigned j; } u;
static int k = 1;
int main(void) {
  int *q = &k;
  return (u.i = 1) + *q != 2;
}
