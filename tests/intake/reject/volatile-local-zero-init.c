/* Outside the slice (original work, Apache-2.0): the implicit zero
   initialisation of the elements of an automatic volatile array that its
   initialiser leaves out (C17 6.7.9p21; Slice.compInitStep; a
   completeness limit, the third volatile flip's N1).
   expect: slice.volatile */
int f(void) { volatile int a[3] = { 1 }; return a[0]; }
