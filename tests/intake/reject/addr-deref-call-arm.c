/* Outside the slice until #908 (original work, Apache-2.0): '&*' of a
   comma or conditional whose value may be a call's, of a function
   returning a pointer to a function pointer. C17 6.5.3.2p3 cancels the
   '&*', and make reaching its closing brace is defined, the value being
   discarded (6.9.1p12); the model evaluates the '*' (c17-162). Its two
   '&*' are the refusals.
   expect: slice.expr */
typedef int (*F)(int);
static int called;
static F g;
static F *make(void) { called = called + 1; }
int main(int argc, char **argv) {
  (void)argv;
  (void)&*(argc > 0 ? make() : &g);
  (void)&*(g, make());
  return called != 2;
}
