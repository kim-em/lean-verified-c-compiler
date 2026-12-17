/* Outside the slice: an equality comparison in double _Complex, the
   common type of a double and a float _Complex operand (C17 6.3.1.8p1,
   6.5.9p4), which neither operand has; an ordered complex comparison is
   a constraint violation (6.5.8p2). Its refusal names the common type
   (original work, Apache-2.0).
   expect: slice.expr */
int eq(double a, float _Complex b) { return a == b; }
