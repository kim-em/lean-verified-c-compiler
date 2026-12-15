/* Outside the first slice (original work, Apache-2.0).
   expect: slice.expr */
int g(int);
int f(int x) { return (*g)(x); }
