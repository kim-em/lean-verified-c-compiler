/* Outside the slice (original work, Apache-2.0): va_copy from a static
   va_list with an initialiser into an automatic one that va_arg reads.
   On this base every va_copy is refused (ExprNode.forbidden?, slice.expr,
   at line 12). Once va_copy is admitted its operands must still be
   automatic va_list objects named directly (Expr.vaObj?, which asks
   .local), and a static object is named by symbol (VarRef.global).
   expect: slice.expr */
#include <stdarg.h>
static va_list g = {{0, 48, 0, 0}};
int f(int n, ...) {
  va_list ap;
  va_copy(ap, g);
  int r = va_arg(ap, int);
  va_end(ap);
  return r + n;
}
int main(void) { return f(1, 2); }
