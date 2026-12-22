/* Outside the slice (original work, Apache-2.0): the bytes of a va_list
   read after va_end. The semantics' va_end makes them indeterminate: a
   character read of one picks a byte (Mem.LoadChar.pick), but a use of
   a wider read of bytes no character read has picked is undefined there
   (the read here is the member lvalue copy[0].gp_offset, an unsigned
   int, the first field of the System V x86-64 layout, psABI 3.5.7),
   where C17 lets va_end make ap unusable as a va_list but leaves its
   bytes readable (6.2.6.1p4, through the character copy), and GCC's
   no-op va_end leaves the initialised bytes unchanged; the typed read
   of the copied bytes is defined in C17 because this target's unsigned
   int has no trap representation and the lvalue has the member's type
   (3.19.2, 3.19.3, 6.2.6.1p5, 6.5p7) (7.16.1.3p2; docs/C-SEMANTICS.md, Variadic functions; decision 72). Variadic definitions are in the slice
   (varargs-defs PR 1a), and so are va_start and va_end (PR 1b), on a
   va_list object used otherwise only as an argument for a va_list
   parameter (Slice.checkVaUses): the byte copy of the ended list (line
   28, which tests/run.sh pins) is refused, slice.expr, so the compiled
   units read no ended list's bytes (the byte copy and the member read
   of a list no va_start or va_end names are admitted,
   accept/va-list-bytes.c; foreign code may still read an ended
   va_list object of theirs, through the environment).
   expect: slice.expr */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  va_end(ap);
  va_list copy;
  __builtin_memcpy(copy, ap, sizeof ap);
  return copy[0].gp_offset != 0;
}
