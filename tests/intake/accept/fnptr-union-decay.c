/* In the slice since fn-ptr F3a (original work, Apache-2.0): a union
   member written in a full expression that also calls or compares
   through a dereferenced function pointer. `*p` designates a function,
   no object (C17 6.5.3.2p4), and decays again (6.3.2.1p4), so it cannot
   overlap the union write (6.5p2): `(*p)(0)` and `*p != 0` are admitted
   as `p(0)` and `p != 0` are (fn-ptr F3a's eighteenth review). */
static union { int i; unsigned j; } u;
static int inc(int x) { return x + 1; }
int main(void) {
  int (*p)(int) = inc;
  if ((u.i = 1) + p(0) != 2) return 1;
  if ((u.i = 2) + (*p)(0) != 3) return 2;
  if ((u.i = 3) + (p != 0) != 4) return 3;
  if ((u.i = 4) + (*p != 0) != 5) return 4;
  return u.j != 4;
}
