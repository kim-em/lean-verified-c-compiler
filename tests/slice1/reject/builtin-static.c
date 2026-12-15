/* Outside the first slice (original work, Apache-2.0): a byte swap or bit
   count is in the slice only where it is evaluated at run time. GCC folds
   it to a constant in a static initialiser and in a case label, but
   lean-c-frontend does not treat it as a constant expression, so it
   rejects both.
   expect: init.not-constant (frontend) */
static unsigned m = __builtin_bswap32(1u);
int main(void) { return (int)(m >> 24); }
