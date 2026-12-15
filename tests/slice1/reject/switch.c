/* Outside the first slice (original work, Apache-2.0): a case label
   reached past the initialiser of an object in scope there.
   expect: slice1.jump-init */
int f(int n) { switch (n) { int x = 2; case 1: return x; } return 0; }
