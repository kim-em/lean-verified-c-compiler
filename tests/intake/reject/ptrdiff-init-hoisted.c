/* Outside the slice (original work, Apache-2.0): a pointer subtraction
   naming the array being initialised, as a later initialiser. It reads
   nothing (`ExprNode.readsNothing`), so as the first initialiser, before
   any store, it is in the slice (tests/intake/accept/ptrdiff.c). As a
   later one, which the frontend evaluates before the object's stores,
   it is refused as naming the object it initialises (`checkHoisted`:
   `Expr.hoistSafe` does not take a subtraction); recognising a
   subtraction within one fixed array there is #710.
   expect: slice.init-order */
long f(void) {
  long z[2] = {0, z + 1 - z};
  return z[1];
}
