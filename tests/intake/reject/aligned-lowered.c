/* Outside the slice (original work, Apache-2.0); issue #844, v10.
   `aligned` may lower an object's alignment (GCC 14;
   lean-c-frontend#350), so `a` has alignment 4 and `__alignof__(a)` is
   4. The slice refuses a scalar object, defined or referred to, whose
   alignment is not its type's (Slice.checkAlign; an array of scalars may
   also have the ABI's 16), so placement never sees a lowered one. A
   member's aligned attribute lowers its alignment only where the member
   or its structure is packed, which the slice refuses (an object of
   such a structure is slice.type, a member access slice.member);
   otherwise the attribute on a member is slice.member-align. A typedef's is the
   frontend's unsupported.attribute. (An alignment query of a declaration the unit does not
   otherwise refer to is folded and not refused: a known wrong value,
   lean-c-frontend#356, #899; the driver refuses `__alignof__` of an
   expression before the slice check, driver.alignof-expr, so this unit
   only reads `a`.)
   expect: slice.align */
long a __attribute__((aligned(4)));
int main(void) { return (int)a; }
