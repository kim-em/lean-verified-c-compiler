/* Outside the first slice (original work, Apache-2.0). Designators put
   the list out of layout order, with a value that has a side effect: in
   lean-c-frontend's step order (list order, since lean-c-frontend#166;
   6.7.9p23 leaves the evaluations' order open) a[1]'s value writes a[0] = 9 before a[0] = 1, so
   f returns 1; gcc 11 -O0 initialises in layout order, a[0] first, so f
   returns 9 (the program exits 8). Where C17 leaves the choice open the
   semantics is to follow GCC (decision 43), and it follows the steps'
   order, so such a list is refused (docs/COMPLETENESS.md).
   expect: slice.init-order */
int f(void) {
  int a[2] = {[1] = (a[0] = 9, 2), [0] = 1};
  return a[0];
}
int main(void) { return f() - 1; }
