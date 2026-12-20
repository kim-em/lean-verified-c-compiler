/* Outside the first slice (original work, Apache-2.0). An initialiser
   names the object it initialises and writes it, and the list has a zero
   step (a[1], not initialised explicitly). lean-c-frontend evaluates the
   value in place (its decision 56) and places the zero of a[1] right
   after the explicit step before it in layout, so a[1] = 9 comes after
   a[1] is zeroed and f returns 9, as gcc 11 -O0 does (the program would
   exit 0). C17 6.7.9p19 leaves the time of the implicit initialisation
   open, and the intake does not rely on the frontend's choice of it, so
   a value that may read or modify the object beside a zero or string
   step is refused, conservatively (Slice.checkInitOrder;
   docs/COMPLETENESS.md). The write is refused before that check: a[1]
   has no .store step, so no store follows it (Slice.selfReadAt?);
   IntakeTests init_order_steps_rejected has the zero-step check alone.
   expect: slice.init-order */
int f(void) {
  int a[3] = {[0] = 1, [2] = (a[1] = 9, 2)};
  return a[1];
}
int main(void) { return f() - 9; }
