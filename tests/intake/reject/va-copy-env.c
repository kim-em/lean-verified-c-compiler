/* Outside the slice: va_copy of a list another function started,
   reached through a void * (C17 7.16p3, 7.16.1.2p2), a diagnostic
   fixture for docs/C-SEMANTICS.md row c17-167: the C semantics' va_copy
   asks a determinate gp_offset (VaListGet), which an environment's list
   may leave indeterminate. va_copy is refused, slice.expr, at the
   va_copy itself (line 14, which tests/run.sh pins, its only refusal;
   the va_end of line 15, admitted, is kept so that the program is
   C17's, 7.16.1.3p2 and 7.16.1p1)
   (original work, Apache-2.0; decision 72).
   expect: slice.expr */
#include <stdarg.h>
int g(void *p) {
  va_list c;
  va_copy(c, *(va_list *)p);
  va_end(c);
  return 0;
}
