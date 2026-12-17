/* Outside the first slice (original work, Apache-2.0). C17 6.7.9p19
   initialises the subobjects in initialiser list order: a[1] (whose value
   writes a[0] = 9), then a[0] = 1, so f returns 1. lean-c-frontend gives
   the initialisation steps in layout order (a[0] first), which would give
   9, so a list whose designators put it out of layout order is refused
   when a value has a side effect or reads an object, until the frontend
   gives the list order (lean-c-frontend#166).
   expect: slice.init-order */
int f(void) {
  int a[2] = {[1] = (a[0] = 9, 2), [0] = 1};
  return a[0];
}
int main(void) { return f() - 1; }
