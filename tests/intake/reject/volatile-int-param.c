/* The control of volatile-bool-param.c (original work, Apache-2.0): a
   volatile int parameter is refused for its type alone, with no _Bool
   refusal.
   expect: slice.type */
int f(volatile int b) { return b; }
