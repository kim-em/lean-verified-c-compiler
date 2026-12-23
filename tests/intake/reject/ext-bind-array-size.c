/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): the second call is through a
   pointer to a function taking a pointer to an array
   (Slice.checkIndirectRigid). With the environment's `void ping(int
   (*p)[]) { }`, returned by `getping` as a `void (*)(int (*)[2])`, both
   calls are defined (C17 6.7.6.2p6, 6.5.2.2p9). Without a contract type
   the semantics may fix `void (int (*)[2])` as `ping`'s type at the first,
   direct call, and the second call, through `void (*)(int (*)[3])`, is
   then undefined. (A pointer to an array of unknown size is not a type
   of the slice, slice.type, so the unit cannot spell the definition's
   type.)
   expect: slice.call */
void ping(int (*)[2]);
void (*getping(void))(int (*)[2]);
int main(void) {
  int a[2], b[3];
  ping(&a);
  ((void (*)(int (*)[3]))getping())(&b);
  return 0;
}
