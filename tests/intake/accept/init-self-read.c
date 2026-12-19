/* In the first slice (original work, Apache-2.0). An initialiser after
   the first reads the object it initialises, with no zero or string step
   in the list. lean-c-frontend evaluates each value at its own step, in
   place (its decision 56, lean-c-frontend#318), so a[0] is read after
   a[0] = 1 and f returns 1, as gcc 11 -O0 does (the program exits 0).
   C17 6.7.9p23 also allows reading a[0] first, an unspecified value, not
   undefined (6.3.2.1p2 does not apply: a has an initializer, and a[0]
   decays a, taking its address, 6.3.2.1p3): the semantics takes one of the
   orders it allows (docs/C-SEMANTICS.md, c17-39). Before decision 56 the
   frontend read a[0] into a temporary before every store, and the
   intake refused this list. */
int f(void) {
  int a[2] = {1, a[0]};
  return a[1];
}
int main(void) { return f() - 1; }
