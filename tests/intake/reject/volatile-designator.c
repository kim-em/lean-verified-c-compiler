/* Outside the first slice (original work, Apache-2.0). A designated
   initialiser of an automatic volatile array: C17 6.7.9p19 initialises
   in the list's order, so a[1] is written before a[0], but the pinned
   lean-c-frontend emits the initialisation steps in layout order, so the
   semantics would write a[0] first (issue #79).
   expect: slice.volatile-designator */
int main(void) {
  volatile int a[2] = { [1] = 2, [0] = 1 };
  return a[0] + a[1] - 3;
}
