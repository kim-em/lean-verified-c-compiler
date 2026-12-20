/* Outside the slice (original work, Apache-2.0): a GNU range designator
   whose value is a pointer subtraction that reads an object, `p`, in its
   right operand. Since lean-c-frontend's decision 56 (lean-c-frontend#318)
   the frontend holds such a value in a __range.N temporary, assigned by
   the range's first store and read by the later one, which the slice
   refuses (Slice.checkLocal; before, the frontend repeated the value at
   each store, and the slice could not establish that the reads see one
   value, tests/intake/reject/range-read.c). The
   subtraction reads nothing of itself (`ExprNode.readsNothing`), but its
   operands must read nothing too.
   expect: slice.range */
static int a[3];
long f(int *p) {
  long r[2] = {[0 ... 1] = (a + 2) - p};
  return r[0];
}
