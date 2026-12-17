/* In the slice since the LeanCFrontend repin (original work, Apache-2.0): the
   typed overflow builtins (__builtin_sadd_overflow and the others), which
   lean-c-frontend elaborates to the generic form, so they are
   Red.overflow at the operand types GCC gives them; and an overflow
   predicate (__builtin_add_overflow_p) in a constant expression, which
   the frontend folds to a constant, so no predicate node reaches the
   slice. A predicate evaluated at run time is refused
   (tests/intake/reject/overflow-p.c). */
#include <limits.h>
enum { P = __builtin_add_overflow_p(INT_MAX, 1, (int)0) };
int main(void) {
  int r;
  unsigned long ur;
  long long lr;
  if (__builtin_sadd_overflow(2, 3, &r) || r != 5) return 1;
  if (!__builtin_umull_overflow(ULONG_MAX, 2ul, &ur) || ur != ULONG_MAX - 1) return 2;
  if (!__builtin_ssubll_overflow(LLONG_MIN, 1ll, &lr) || lr != LLONG_MAX) return 3;
  return P ? 42 : 4;
}
