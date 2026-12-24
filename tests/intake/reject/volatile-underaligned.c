/* Outside the slice (original work, Apache-2.0): a volatile object whose
   GNU aligned attribute lowers its alignment below its type's. GCC
   honours it, but the semantics' accesses ask the type's alignment
   (C.accessOf), so the intake refuses it as it refuses an ordinary
   under-aligned object (Slice.checkAlign, QualType.unVol).
   expect: slice.align */
char pad = 1;
volatile int x __attribute__((aligned(1))) = 7;
int main(void) { x = 8; return x + pad; }
