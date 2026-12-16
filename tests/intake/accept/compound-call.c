/* Original work, Apache-2.0. A compound assignment whose right operand
   calls a function that modifies the left operand in an argument
   (C17 6.5.2.2p10, 6.5.16.2p3): the argument's side effect comes before
   the call, and the compound assignment, a single evaluation with respect
   to the call whose store needs its value, after it. So each is defined,
   and reads the left operand's new value. ext_ten is defined in
   accept-env/compound-call.c, so one call returns from the environment. */
int ext_ten(int a);
static int id(int a) { return a; }
static int ten(int a) { return 10 * a; }
static int *idp(int *p) { return p; }
int main(void) {
  int i = 5;
  i += id(i++);
  if (i != 11) return 1;
  int x = 1;
  x += ten(x = 4);
  if (x != 44) return 2;
  /* A comma after the call keeps it before the compound assignment. */
  int y = 0;
  y += (ten(y = 3), 4);
  if (y != 7) return 3;
  /* The builtins are sequenced as calls are. */
  unsigned z = 0;
  z += __builtin_popcount(z = 7);
  if (z != 10) return 4;
  int e = 1;
  e += ext_ten(e = 2);
  if (e != 22) return 5;
  /* On pointers. */
  int a[4] = {1, 2, 3, 4};
  int *p = a;
  p += id((p = a + 1, 1));
  if (*p != 3) return 6;
  int *q = a;
  q += *idp(q++);
  if (*q != 3) return 7;
  return 42;
}
