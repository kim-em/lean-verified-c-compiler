/* Outside the slice (original work, Apache-2.0); issue #1121.
   `(void *)(void *)0` is a null pointer but no null pointer constant
   (C17 6.3.2.3p3). The pinned frontend converts it to `int *` by
   `nullToPointer`, as it would a null pointer constant, and the slice
   refuses that conversion of a pointer other than `(void *)0`
   (Slice.checkConv) wherever it appears: an initialiser too, although
   there the value, a null pointer, is right.
   expect: slice.conv */
int main(void) {
  int *p = (void *)(void *)0;
  return p != 0;
}
