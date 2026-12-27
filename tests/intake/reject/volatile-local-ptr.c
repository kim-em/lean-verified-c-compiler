/* Outside the slice (original work, Apache-2.0): a volatile pointer
   object (`int *volatile`), automatic, is not one of the slice's
   volatile objects (Slice.checkLocal's checkObjTyV; a completeness
   limit, the third volatile flip's R1).
   expect: slice.volatile */
int x;
int f(void) { int *volatile p = &x; return *p; }
