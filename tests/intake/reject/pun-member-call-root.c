/* Outside the slice (original work, Apache-2.0); #599 C2. A byte member
   store through a conversion of a call's result, ((union u *)h())->c = 1:
   no member path the semantics recognises (C.ptrRoot), and not a read in
   place (the slice.pun read lift admits the read), so slice.pun still
   refuses it.
   expect: slice.pun */
union u { unsigned i; unsigned char c; };
union u g;
void *h(void) { return &g; }
void f(void) { ((union u *)h())->c = 1; }
