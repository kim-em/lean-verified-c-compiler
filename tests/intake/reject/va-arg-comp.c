/* Outside the slice (original work, Apache-2.0): va_arg at a type that
   names a structure, a pointer to one (varargs-defs PR 2, decision 72;
   docs/C-SEMANTICS.md, the flexible-member compatibility entry). The
   semantics' type check of va_arg (C.VaArgOK) compares the type with
   the argument's across translation units by layout (C.CompMatch), so
   a 'struct S *' passed from a unit whose S ends in 'char data[]' and
   read here, where S ends in 'char data[1]', would be undefined, though
   C17 makes the two compatible (6.2.7p1, 6.7.6.2p6).
   expect: slice.va-arg-comp */
#include <stdarg.h>
struct S { char tag; char data[1]; };
int first_tag(int n, ...) {
  va_list ap;
  va_start(ap, n);
  struct S *p = va_arg(ap, struct S *);
  va_end(ap);
  return p->tag;
}
