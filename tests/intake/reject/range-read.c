/* Outside the first slice (original work, Apache-2.0). A GNU range
   designator whose value reads an object, i. Since lean-c-frontend's
   decision 56 (lean-c-frontend#318) the frontend holds such a value in
   a __range.N temporary, assigned by the range's first store and read
   by the later one, which the slice refuses (Slice.checkLocal). Before,
   the frontend gave each element of the range a store of the value, so
   i was read once per element: the semantics makes the stores in list
   order but evaluates the values in any order (C17 6.7.9p23), so ++i
   could come between the two reads, giving {0, 1, 1} and a division by
   zero. GCC 11.5 at -O0 -fPIE reads i once, before ++i, and stores that
   value into a[0] and a[1] (at -O1 and -O2 it folds f to return 1), so
   a[0] == a[1] and f returns 1; GCC documents only that the value's
   side effects are not repeated for each element, not that a value
   with none is read once. A replicated value is accepted only when it
   reads no object.
   expect: slice.range */
int f(void) {
  int i = 0;
  int a[3] = {[0 ... 1] = i, [2] = ++i};
  return 1 / (a[0] == a[1]);
}
int main(void) { return f() - 1; }
