/* In the slice (original work, Apache-2.0); #599 C2. A byte member
   access through a type-changing conversion beside an unsequenced write
   to a variable, not through a union member or a pointer: the write
   cannot share the byte's bytes (it is another object), so
   slice.pun-unseq does not refuse it (Slice.fullChecks,
   FullFacts.riskyWrite). */
int putchar(int c);

struct ne { int kind; unsigned char type[4]; };
static struct ne n = { 1, { 2, 0, 0, 0 } };
void *p = &n;
int x;

int main(void) {
  int r = (x = 1) + ((struct ne *)p)->type[0];
  putchar('0' + r);
  putchar('0' + x);
  putchar('\n');
  return 0;
}
