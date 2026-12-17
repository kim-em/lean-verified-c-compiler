/* Outside the slice: a comparison of __int128 values. Its refusal names
   the operand type, so it is not read as a floating one (original work,
   Apache-2.0).
   expect: slice.expr */
int lt(__int128 a, __int128 b) { return a < b; }
