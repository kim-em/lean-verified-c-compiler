/* Outside the first slice (original work, Apache-2.0). An initialiser
   after the first names the object it initialises and writes it:
   lean-c-frontend (since 63fa194, lean-c-frontend#166) evaluates such a
   value into a temporary before every store of the object, so the
   write a[1] = 9 comes before a[1]'s zero step and f returns 0; gcc 11
   -O0 evaluates it in layout order, after a[1] is zeroed, so f returns 9
   (the program exits 0). Where C17 leaves the choice open the semantics
   is to follow GCC (decision 43), so such a value is refused
   (docs/COMPLETENESS.md).
   expect: slice.init-order */
int f(void) {
  int a[3] = {[0] = 1, [2] = (a[1] = 9, 2)};
  return a[1];
}
int main(void) { return f() - 9; }
