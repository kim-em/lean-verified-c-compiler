/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   conditional whose false arm is a call returning an object pointer
   (Expr.callValued follows both arms). The model evaluates the '*' of the
   call's value (c17-162); the conditional case is refused conservatively.
   expect: slice.expr */
static int called;
static int g;
static int *make(void) { called = called + 1; }
int main(int argc, char **argv) {
  (void)argv;
  (void)&*(argc > 5 ? &g : make());
  return called != 1;
}
