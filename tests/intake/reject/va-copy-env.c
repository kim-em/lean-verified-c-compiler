/* Outside the slice: va_copy of a list another function started,
   reached through a void * (C17 7.16p3, 7.16.1.2p2), a diagnostic
   fixture for docs/C-SEMANTICS.md row c17-167: the C semantics' va_copy
   asks a determinate gp_offset (VaListGet), which an environment's list
   may leave indeterminate. The varargs builtins are refused,
   slice.expr (original work, Apache-2.0; decision 72).
   expect: slice.expr */
#include <stdarg.h>
int g(void *p) {
  va_list c;
  va_copy(c, *(va_list *)p);
  va_end(c);
  return 0;
}
