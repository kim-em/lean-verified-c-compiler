/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.stmt */
int f(int n) { goto out; out: return n; }
