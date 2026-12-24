/* Outside the slice (original work, Apache-2.0): va_arg of a static
   va_list with an initialiser. An object of static storage is named by
   symbol (VarRef.global), never as a local (Slice.Expr.vaObj? asks
   .local), so the va_arg's operand is refused, whatever the initialiser
   wrote; slice.va-list-init needs to refuse automatic lists only.
   expect: slice.va-arg-list */
#include <stdarg.h>
int f(int n, ...) {
  static va_list ap = {{0, 48, 0, 0}};
  int r = va_arg(ap, int);
  return r + n;
}
int main(void) { return f(1, 2); }
