/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   call of a function taking a function pointer (a parameter type fn-ptr
   F3b-i admits), called directly and through a pointer, with a null
   argument. C17 6.5.3.2p3 cancels the '&*', and make reaching its
   closing brace is defined, the value being discarded (6.9.1p12); the
   model evaluates the '*' (c17-162). Its two '&*' are the refusals.
   expect: slice.expr */
typedef int (*F)(int);
static int called;
static int *make(F f) { called = called + (f == 0); }
int main(void) {
  int *(*g)(F) = make;
  (void)&*make(0);
  (void)&*g(0);
  return called != 2;
}
