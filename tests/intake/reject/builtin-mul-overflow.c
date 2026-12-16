/* Outside the first slice (original work, Apache-2.0):
   __builtin_mul_overflow, which the lowering does not compute yet
   (__builtin_add_overflow and __builtin_sub_overflow are in the slice
   since milestone 4).
   expect: slice.expr */
int f(int x) { int y; return __builtin_mul_overflow(x, x, &y) ? 0 : y; }
