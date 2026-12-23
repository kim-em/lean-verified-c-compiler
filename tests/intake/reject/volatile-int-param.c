/* The control of volatile-bool-param.c (original work, Apache-2.0): a
   volatile int parameter is refused as a volatile parameter alone
   (Slice.checkLocal, c-2c), with no _Bool refusal.
   expect: slice.volatile */
int f(volatile int b) { return b; }
