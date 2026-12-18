/* Outside the slice (original work, Apache-2.0): the bytes of a va_list
   read after va_end. The semantics' va_end makes them indeterminate: a
   character read of one picks a byte (Mem.LoadChar.pick), but a use of
   a wider read of bytes no character read has picked is undefined there
   (the read here is of gp_offset, an unsigned int first field in the
   System V x86-64 layout, psABI 3.5.7), where C17 lets va_end make
   ap unusable as a va_list but leaves its bytes readable, and GCC's
   no-op va_end leaves the initialised bytes unchanged (7.16.1.3p2,
   6.2.6.1p4; docs/C-SEMANTICS.md, Variadic functions; decision 72). Variadic definitions (slice.function) and the
   varargs builtins (slice.expr) are outside the slice; there is no
   caller here, so the slice.function diagnostic is the definition's.
   expect: slice.function */
#include <stdarg.h>
int f(int n, ...) {
  va_list ap;
  va_start(ap, n);
  va_end(ap);
  va_list copy;
  __builtin_memcpy(&copy, &ap, sizeof ap);
  return ((unsigned *)&copy)[0] != 0;
}
