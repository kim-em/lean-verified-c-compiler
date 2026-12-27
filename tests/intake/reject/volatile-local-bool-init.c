/* Outside the slice (original work, Apache-2.0): a volatile _Bool
   automatic object and its initialiser: neither is of the slice's
   volatile objects (Slice.checkLocal, Slice.compInitStep; a completeness
   limit, the third volatile flip's R1 and R3).
   expect: slice.volatile */
int f(void) { volatile _Bool b = 1; return b; }
