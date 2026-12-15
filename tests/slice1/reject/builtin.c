/* Outside the first slice (original work, Apache-2.0): __builtin_trap,
   whose abnormal termination the semantics does not model yet (the byte
   swap and bit counts are in the slice since milestone 4).
   expect: slice1.expr */
int f(int x) { if (x) __builtin_trap(); return x; }
