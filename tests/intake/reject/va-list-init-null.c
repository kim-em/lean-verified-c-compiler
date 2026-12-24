/* Outside the slice (original work, Apache-2.0): a va_list of a variadic
   function written by its declaration's initialiser, never started
   (C17 7.16.1.1p2), and read by va_arg. The initialiser starts on the line
   after the declarator, so the refusal is pinned at the declaration.
   expect: slice.va-list-init */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap =
    {{0, 48, 0, 0}};
  int r = va_arg(ap, int);
  return r + n;
}
int main(void) { return f(1, 2); }
