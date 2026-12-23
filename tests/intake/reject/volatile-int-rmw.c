/* The control of volatile-bool-compound.c and volatile-bool-incdec.c
   (original work, Apache-2.0): a volatile int's compound assignment and
   '++' are refused as volatile read-modify-writes, with no _Bool refusal.
   expect: slice.volatile */
void f(volatile int *p) { *p += 256; (*p)++; }
