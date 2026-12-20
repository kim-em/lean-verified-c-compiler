/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   call through '&make' (fn-ptr F3b-i's '&f') and through a function
   pointer cast to another type and back (6.3.2.3p8), of a function
   returning an object pointer. C17 6.5.3.2p3 cancels the '&*', and make
   reaching its closing brace is defined, the value being discarded
   (6.9.1p12); the model evaluates the '*' (c17-162). Its two '&*' are
   the refusals.
   expect: slice.expr */
static int called;
static int *make(void) { called = called + 1; }
int main(void) {
  (void)&*(&make)();
  (void)&*((int *(*)(void))(long (*)(void))make)();
  return called != 2;
}
