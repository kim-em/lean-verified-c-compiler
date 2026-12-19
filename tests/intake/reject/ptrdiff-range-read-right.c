/* Outside the slice (original work, Apache-2.0): a GNU range designator
   whose value is a pointer subtraction that reads an object, `p`, in its
   right operand. Each element of the range stores the value again, so
   `p` is read once per element, and the slice cannot establish that the
   reads see one value (tests/intake/reject/range-read.c). The
   subtraction reads nothing of itself (`ExprNode.readsNothing`), but its
   operands must read nothing too.
   expect: slice.range */
static int a[3];
long f(int *p) {
  long r[2] = {[0 ... 1] = (a + 2) - p};
  return r[0];
}
