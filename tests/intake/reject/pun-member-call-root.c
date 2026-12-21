/* Outside the slice (original work, Apache-2.0); #599 C2. A byte member
   access through a conversion of a call's result, ((union u *)h())->c:
   no member path the semantics recognises (C.ptrRoot), so slice.pun
   still refuses it.
   expect: slice.pun */
union u { unsigned i; unsigned char c; };
union u g;
void *h(void) { return &g; }
int f(void) { return ((union u *)h())->c; }
