/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.stmt */
int f(int n) { while (1) { if (n) break; } return n; }
