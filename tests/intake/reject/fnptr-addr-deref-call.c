/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   call returning a pointer to a function. C17 6.5.3.2p3 cancels the
   '&*', so this is '(void)make();', and make reaching its closing brace
   is defined, the value being discarded (6.9.1p12); the model evaluates
   the '*' of the call's missing value (c17-162; every call operand of
   '&*' is refused since fn-ptr F3b-i, the other pointer types in the
   addr-deref-call-*.c fixtures).
   Its one '&*' is the one refusal.
   expect: slice.expr */
typedef int (*F)(int);
static int called;
static F make(void) { called = 1; }
int main(void) {
  (void)&*make();
  return called != 1;
}
