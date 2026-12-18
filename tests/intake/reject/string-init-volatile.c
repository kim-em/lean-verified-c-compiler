/* Outside the slice (original work, Apache-2.0): an automatic array with
   a volatile part initialised from a string literal has no step of the semantics
   (Step.initString asks hasVolatile false; Slice.strArrOk).
   expect: slice.init */
int f(void) {
  int n = 0;
  n++;
  volatile char s[3] = "ab";
  return s[0] + n;
}
