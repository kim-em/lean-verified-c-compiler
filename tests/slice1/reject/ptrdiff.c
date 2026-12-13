/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.expr */
int f(int *a, int *b) { return (int)(a - b); }
