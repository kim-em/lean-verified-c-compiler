/* Outside the slice (original work, Apache-2.0); issue #844, v10.
   `aligned` may lower an object's alignment (GCC 14;
   lean-c-frontend#350), so `a` has alignment 4 and `__alignof__(a)` is
   4. The slice refuses a scalar object whose alignment is not its type's
   (Slice.checkAlign; an array of scalars may also have the ABI's 16), and
   any declaration with an alignment below its type's, referred to or not
   (Slice.loweredAlign), so placement never sees a lowered one; a member's
   is refused as slice.member-align and a typedef's by the frontend.
   expect: slice.align */
long a __attribute__((aligned(4)));
static unsigned long x = __alignof__(a);
int main(void) { return x; }
