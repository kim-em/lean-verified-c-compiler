/* Outside the first slice (original work, Apache-2.0): __builtin_memcpy,
   whose block copy the semantics does not model yet (the byte swaps, the
   bit counts, __builtin_unreachable and __builtin_trap are in the slice
   since milestone 4).
   expect: slice1.expr */
int f(int x) { int y; __builtin_memcpy(&y, &x, sizeof x); return y; }
