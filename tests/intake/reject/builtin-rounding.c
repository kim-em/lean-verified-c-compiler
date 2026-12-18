/* Outside the slice (original work, Apache-2.0): __builtin_floor, which
   lean-c-frontend gives a node of its own (Builtin.toIntegral,
   kim-em/lean-c-frontend#230) that the semantics has no rule for; so are
   ceil, trunc, round, rint and their f and l forms (the double operand
   and result are outside the slice too, slice.type).
   expect: slice.builtin */
double f(double x) { return __builtin_floor(x); }
