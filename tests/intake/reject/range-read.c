/* Outside the first slice (original work, Apache-2.0). A GNU range
   designator whose value reads an object, i. Since lean-c-frontend's
   decision 56 (lean-c-frontend#318) the frontend holds such a value in
   a __range.N temporary, which the slice refuses (Slice.checkLocal).
   Read once per element instead, i could be read once before ++i and
   once after it (the values are indeterminately sequenced, C17
   6.7.9p23), giving {0, 1, 1} and a division by zero. GCC 11.5 at -O0
   -fPIE reads i once for the range value, before ++i, and again for
   [2] after it (at -O1 and -O2 it folds f to return 1), so f returns 1.
   expect: slice.range */
int f(void) {
  int i = 0;
  int a[3] = {[0 ... 1] = i, [2] = ++i};
  return 1 / (a[0] == a[1]);
}
int main(void) { return f() - 1; }
