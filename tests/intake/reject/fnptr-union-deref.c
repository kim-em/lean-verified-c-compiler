/* Outside the slice (original work, Apache-2.0): the control for
   accept/fnptr-union-decay.c. A dereference of an object pointer is an
   access that may overlap the union write, so the full expression is
   refused as before: here a character read beside a write to a union
   reached through a pointer, which may be into storage with no declared
   layout (since d72-unions U1 an `int` read is admitted, and since UA4′
   a union variable's member write is too).
   expect: slice.union-unseq */
union U { int i; unsigned j; };
static union U u;
static union U *up = &u;
static unsigned char k = 1;
int main(void) {
  unsigned char *q = &k;
  return (up->i = 1) + *q != 2;
}
