/* Outside the slice (original work, Apache-2.0); issue #844, v10.
   `aligned` may lower an object's alignment (GCC 14;
   lean-c-frontend#350), so `a` has alignment 4 and `__alignof__(a)` is
   4. The slice refuses a scalar object, defined or referred to, whose
   alignment is not its type's (Slice.checkAlign; an array of scalars may
   also have the ABI's 16), so placement never sees a lowered one. A
   member's aligned attribute lowers its alignment only in a packed
   structure, which the slice refuses (slice.member); outside one, the
   attribute on a member is slice.member-align. A typedef's is the
   frontend's unsupported.attribute. (An alignment query of a declaration the unit does not
   otherwise refer to is folded and not refused: a known wrong value,
   lean-c-frontend#356, #899.)
   expect: slice.align */
long a __attribute__((aligned(4)));
static unsigned long x = __alignof__(a);
int main(void) { return x; }
