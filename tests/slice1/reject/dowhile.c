/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.stmt */
int f(int n) { do n--; while (n > 0); return n; }
