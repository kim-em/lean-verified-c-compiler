/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   comma expression whose right operand is a call, of a function returning
   an object pointer, alone (addr-deref-call-arm.c has a conditional too).
   C17 6.5.3.2p3 cancels the '&*', and make reaching its closing brace is
   defined, the value being discarded (6.9.1p12); the model evaluates the
   '*' (c17-162).
   expect: slice.expr */
static int called;
static int g;
static int *make(void) { called = called + 1; }
int main(void) {
  (void)&*(g, make());
  return called != 1;
}
