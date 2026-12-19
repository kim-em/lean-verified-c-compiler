/* Outside the first slice (original work, Apache-2.0). An initialiser
   writes a[2], and a later explicit initialiser stores 0 there. In list
   order (C17 6.7.9p19, the semantics' Step.initStore) the store of 0
   comes after the write, so f returns 0; gcc 11 -O0 -fPIE zeroes the
   48-byte array first, skips the explicit stores of 0, and returns 9
   (the program exits 0 under gcc). With eleven elements gcc makes the
   store and returns 0. A write to a subobject that a later step stores
   is accepted only when that store's value elaborates to a nonzero integer
   constant with no conversion node
   (Slice.selfReadAt?, nonzeroStored; docs/COMPLETENESS.md).
   expect: slice.init-order */
int f(void) {
  int a[12] = {1, (a[2] = 9, 2), 0, 0, 0, 0, 0, 0, 0, 0, 0, 0};
  return a[2];
}
int main(void) { return f() - 9; }
