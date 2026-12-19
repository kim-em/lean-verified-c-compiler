/* Outside the slice (original work, Apache-2.0): a relational
   comparison of pointers to functions, which C17 6.5.8p2 does not allow
   (its operands are pointers to object types).
   expect: expr.type (frontend) */
static int f(int x) { return x; }
static int g(int x) { return -x; }
int main(void) {
  int (*p)(int) = f;
  int (*q)(int) = g;
  return p < q;
}
