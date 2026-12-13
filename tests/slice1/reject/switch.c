/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.stmt */
int f(int n) { switch (n) { case 1: return 2; } return 0; }
