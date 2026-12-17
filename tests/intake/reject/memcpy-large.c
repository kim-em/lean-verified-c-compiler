/* Outside the slice (original work, Apache-2.0): __builtin_memcpy of a
   constant size above 4096 bytes.
   expect: slice.expr */
int main(void) { char a[5000], b[5000]; a[0] = 1; __builtin_memcpy(b, a, 4097); return b[0]; }
