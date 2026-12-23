/* Outside the slice (original work, Apache-2.0): a volatile object of
   pointer type (c-2c: Slice.volObjTy, a completeness limit). Read after
   its pointee died, its value is indeterminate (C17 6.2.4p2) but may be
   an unspecified value (3.19.2-3.19.3), so the discarded volatile read
   completes; the semantics has no volatile access of a pointer to a dead
   block (VolAbi, Step.volUB, docs/C-SEMANTICS.md, Restrictions of the
   supported domain, 2), so the object is refused.
   expect: slice.volatile */
int *volatile p;
int main(void) {
  {
    int x;
    p = &x;
  }
  p;
  return 0;
}
