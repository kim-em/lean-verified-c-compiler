/* Outside the slice: a compound assignment to a _Bool, whose result
   converts by a comparison with 0 rather than as an integer conversion,
   is not yet lowered (original work, Apache-2.0).
   expect: slice1.expr */
_Bool b;
void f(void) { b += 2; }
