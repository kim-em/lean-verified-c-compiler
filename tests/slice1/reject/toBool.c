/* Outside the first slice (original work, Apache-2.0).
   expect: slice1.type */
int f(int *p) { return p != 0 && (_Bool)p; }
