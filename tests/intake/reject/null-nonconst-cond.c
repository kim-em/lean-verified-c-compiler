/* Outside the slice (original work, Apache-2.0); issue #1121.
   `(void *)(void *)0` is a null pointer but no null pointer constant
   (C17 6.3.2.3p3), so the conditional has type `void *` (6.5.15p6), and
   GCC's `+ 1` adds one byte (GNU arithmetic on `void *`): main returns 1.
   The pinned frontend takes it for a null pointer constant and types the
   conditional `int *`, which would make the difference 4. The slice
   refuses the frontend's `nullToPointer` conversion of a pointer other
   than `(void *)0` (Slice.checkConv).
   expect: slice.conv */
int a[4];
int main(int argc, char **argv) {
  (void)argv;
  char *q = (char *)(argc ? a : (void *)(void *)0);
  char *r = (char *)((argc ? a : (void *)(void *)0) + 1);
  return (int)(r - q);
}
