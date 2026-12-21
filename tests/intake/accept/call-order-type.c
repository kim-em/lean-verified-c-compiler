/* Original work, Apache-2.0. The effective type rule (decision 72;
   docs/C-SEMANTICS.md, slice.call-order; Slice.typeMayAlias): the
   store to `ix`, a `long` whose address is taken, follows `toi`'s body,
   which may run between it and the read of `*r`, a `double`, in
   `same`'s first argument (the read in `toi`'s argument precedes the
   body, C17 6.5.2.2p10). An access
   of a `double` to `ix`'s bytes would be undefined (C17 6.5p6, 6.5p7),
   so the two are distinct objects in every defined execution, and this
   is defined. The shape is SQLite's sqlite3VdbeMemNumerify. */
static void take(long *p) { *p = 5; }
static int same(double r, long i) { return r == (double)i; }
static long toi(double r) { return (long)r; }
static int g(double *r) {
  long ix;
  take(&ix);
  return same(*r, (ix = toi(*r))) && ix == 3;
}
int main(void) {
  double d = 3.0;
  return g(&d) ? 0 : 1;
}
