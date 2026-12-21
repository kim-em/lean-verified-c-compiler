/* Original work, Apache-2.0; c17-162. Expr.callValued stops at a
   conversion: here the conditional's arm is make()'s value converted to
   'const int *' (C17 6.5.15p6), a use of the value, so the '&*' over it is
   admitted (make returns a valid pointer). Both arms are taken. */
static int g = 3;
static const int c = 4;
static int *make(void) { return &g; }
static const int *pick(int k) { return &*(k ? make() : &c); }
int main(void) {
  return *pick(1) != 3 || *pick(0) != 4;
}
