/* In the first slice (original work, Apache-2.0). A later initialiser
   writes an element an earlier one stored. C17 does not fix the result:
   6.5.17p2 sequences the write of 9 before the comma's value 2 and
   6.7.9p19 orders the initialisations, but 6.7.9p23 lets the comma be
   evaluated before a[0] is initialised to 1, leaving 1. gcc 11 -O0 and
   lean-cc evaluate each value in place, at its own step (lean-c-frontend's
   decision 56), so a[0] ends as 9 and f returns 9 (the program exits 0),
   one of the results C17 allows (docs/C-SEMANTICS.md, c17-39). Accepted
   (Slice.selfReadAt?: a write to a stored element). */
int f(void) {
  int a[2] = {1, (a[0] = 9, 2)};
  return a[0];
}
int main(void) { return f() - 9; }
