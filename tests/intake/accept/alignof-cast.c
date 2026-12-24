/* Original work, Apache-2.0; issue #899, lean-c-frontend#462. GNU
   __alignof__ of the pointee of a pointer cast from long *: GCC 11 and 14
   and the pinned frontend all give 8. The driver refused every
   expression operand with a cast (driver.alignof-expr) until the
   frontend's fix of casts of cast pointer offsets (lean-c-frontend#481)
   was pinned; the forms of that defect are tests/lean/DriverTests.lean,
   alignof_cast_gcc. Its control with no cast is
   tests/intake/driver-accept/alignof-no-comma.c. The program exits 0
   when the query has GCC's value. */
long *p;
int main(void) { return __alignof__(*(char *)p) != 8; }
