/* Outside the slice (original work, Apache-2.0); #599 C2. A byte member
   store through a conversion of pointer arithmetic, ((union u
   *)((unsigned char *)&g + 1 - 1))->c = 1: no member path the semantics
   recognises (C.ptrRoot), and not a read in place (the slice.pun read
   lift lets the read pass slice.pun), so slice.pun still refuses it.
   expect: slice.pun */
union u { unsigned i; unsigned char c; };
union u g;
void f(void) { ((union u *)((unsigned char *)&g + 1 - 1))->c = 1; }
