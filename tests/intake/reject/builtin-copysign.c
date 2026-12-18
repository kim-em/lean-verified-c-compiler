/* Outside the slice (original work, Apache-2.0): __builtin_copysign,
   which lean-c-frontend gives a node of its own (Builtin.copysign,
   kim-em/lean-c-frontend#230) that the semantics has no rule for (the
   double operands and result are outside the slice too, slice.type).
   expect: slice.builtin */
double f(double x, double y) { return __builtin_copysign(x, y); }
