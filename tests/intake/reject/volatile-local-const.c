/* Outside the slice (original work, Apache-2.0): a const volatile
   automatic object and a const volatile parameter (Slice.checkLocal; a
   completeness limit, the third volatile flip's R2).
   expect: slice.volatile */
int f(const volatile int p) { const volatile int c = 1; const volatile int a[2] = { 1, 2 }; return c + p + a[0]; }
