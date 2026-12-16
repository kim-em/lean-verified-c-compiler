/* Outside the slice (original work, Apache-2.0): a use of the value of
   __builtin_memcpy, of type void *, which the slice admits only where it
   is discarded.
   expect: slice.expr */
int main(void) { char a[4] = { 1, 2, 3, 4 }, b[4]; if (__builtin_memcpy(b, a, 4)) return b[0]; return 0; }
