/* Outside the slice: va_copy of a list another function started,
   reached through a void * (C17 7.16p3, 7.16.1.2p2). Since
   varargs-defs PR 3 the semantics copies such a list's bytes as they
   are (Red.vaCopy, C/SemTestsVarargs.lean va_copy_env_gp_indet), and
   the intake admits va_copy of the function's own automatic va_list
   objects only: this one is refused at line 14, which tests/run.sh pins,
   for its operand (slice.expr, Slice.vaOperandMsg) and for the pointer
   to a va_list its cast makes (slice.va-list-ptr), and for nothing else
   (the va_end of line 15, admitted, is kept so that the program is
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
