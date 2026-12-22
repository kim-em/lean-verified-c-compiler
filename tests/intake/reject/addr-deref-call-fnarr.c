/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   call returning a pointer to an array of function pointers, a result
   type fn-ptr F3b-i admits. C17 6.5.3.2p3 cancels the '&*', and make
   reaching its closing brace is defined, the value being discarded
   (6.9.1p12); the model evaluates the '*' (c17-162). Its one '&*' is the
   one refusal.
   expect: slice.expr */
typedef int (*F)(int);
static int called;
static F (*make(void))[2] { called = 1; }
int main(void) {
  (void)&*make();
  return called != 1;
}
