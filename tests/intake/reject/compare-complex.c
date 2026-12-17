/* Outside the slice: an equality comparison of double _Complex values
   (an ordered one is a constraint violation, C17 6.5.8p2). Its refusal
   names the operand type (original work, Apache-2.0).
   expect: slice.expr */
int eq(double _Complex a, double b) { return a == b; }
