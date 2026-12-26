/* Outside the slice (original work, Apache-2.0): a volatile parameter of
   a K&R definition, which receives the promoted argument at the type
   without its qualifiers (Slice.checkFunction; a completeness limit, the
   third volatile flip).
   expect: slice.type */
int f(b) volatile int b; { return b; }
int g(void) { return f(1); }
