/* Outside the slice (original work, Apache-2.0): __builtin_memcpy whose
   size is not an integer constant (the slice admits a constant from 0 to
   4096, such as 16 or sizeof x; the byte swaps, the bit counts,
   __builtin_unreachable and __builtin_trap are in the slice since
   milestone 4).
   expect: slice.expr */
int f(int x, unsigned long n) { int y; __builtin_memcpy(&y, &x, n); return y; }
