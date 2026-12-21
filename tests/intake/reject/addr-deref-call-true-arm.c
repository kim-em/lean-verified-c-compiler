/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   conditional whose true arm is a call returning an object pointer, alone
   (addr-deref-call-arm.c has a comma too; Expr.callValued follows both
   arms). The model evaluates the '*' of the call's value (c17-162).
   expect: slice.expr */
static int called;
static int g;
static int *make(void) { called = called + 1; }
int main(void) {
  (void)&*(g == 0 ? make() : &g);
  return called != 1;
}
