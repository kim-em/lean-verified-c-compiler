/* Outside the slice (original work, Apache-2.0); the slice.pun read
   lift. The address of a byte member taken through a type-changing
   conversion written inline, &((struct S *)&g + 1 - 1)->c, escapes into
   a variable, and a store through it is unsequenced with a store to the
   union's other member (#455): not a read in place, so slice.pun refuses
   the address (and the conversion of &g under it).
   expect: slice.pun */
struct S { unsigned char c; };
static union U { unsigned i; struct S s; } g = { .i = 0 };
int f(void) {
  unsigned *q = (unsigned *)&g;
  unsigned char *p = &((struct S *)&g + 1 - 1)->c;
  return ((*q = 1u) != 0) + ((*p = 1) != 0);
}
