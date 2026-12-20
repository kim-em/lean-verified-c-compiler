/* Refused by the driver (original work, Apache-2.0); PR #887 review
   round 4, lean-c-frontend#382: the guard's other half, two C names of
   one function symbol (Program.sharedFunctions), with the
   __builtin_constant_p token coming from a macro expansion.
   expect: driver.asm-shared-fold */
int f(void) __asm__("shared_fn");
int g(void) __asm__("shared_fn");
int f(void) { return 1; }
#define CONSTANT_P(e) __builtin_constant_p(e)
int x;
int main(void) { return CONSTANT_P((&f == &g) ? (double)x : 1.0); }
