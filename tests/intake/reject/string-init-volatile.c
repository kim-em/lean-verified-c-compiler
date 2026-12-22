/* Outside the slice (original work, Apache-2.0): an automatic array with
   a volatile part, and its initialiser from a string literal (c-2c:
   Slice.checkLocal, Slice.compInitStep, a completeness limit).
   expect: slice.volatile */
int f(void) {
  int n = 0;
  n++;
  volatile char s[3] = "ab";
  return s[0] + n;
}
