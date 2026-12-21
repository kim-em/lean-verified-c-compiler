/* The control of volatile-bool-compound.c and volatile-bool-incdec.c
   (original work, Apache-2.0): a volatile int's compound assignment and
   '++' are refused for the volatile types alone, with no _Bool refusal.
   expect: slice.type */
void f(volatile int *p) { *p += 256; (*p)++; }
