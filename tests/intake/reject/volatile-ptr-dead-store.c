/* Outside the slice (original work, Apache-2.0): a volatile object of
   pointer type (c-2c: Slice.volObjTy, a completeness limit). The pointer
   stored to it points to a dead object, an indeterminate value (C17
   6.2.4p2) that may be an unspecified one (3.19.2-3.19.3) and is then
   stored (6.5.16.1p2); the semantics has no volatile store of it (VolAbi,
   docs/C-SEMANTICS.md, Restrictions of the supported domain, 2), so the
   object is refused.
   expect: slice.volatile */
int *src;
int *volatile dst;
int main(void) {
  {
    int x;
    src = &x;
  }
  dst = src;
  return 0;
}
