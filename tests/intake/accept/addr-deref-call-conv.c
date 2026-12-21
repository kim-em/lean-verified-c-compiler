/* Original work, Apache-2.0; c17-162. Expr.callValued stops at a
   conversion: here the conditional's arm is make()'s value converted to
   'const int *' (C17 6.5.15p6), a use of the value, so the '&*' over it is
   admitted (make returns a valid pointer). */
static int g = 3;
static const int c = 4;
static int *make(void) { return &g; }
int main(int argc, char **argv) {
  (void)argv;
  const int *p = &*(argc > 0 ? make() : &c);
  return *p != 3;
}
