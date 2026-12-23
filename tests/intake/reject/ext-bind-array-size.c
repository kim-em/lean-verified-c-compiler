/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): calls with arguments through a
   pointer to a function type without a prototype (`void (*)()`,
   Slice.checkIndirectRigid). With the environment's `void ping(int
   (*p)[]) { }` (returned by `getping`), both calls are defined (C17 6.7.6.2p6, 6.5.2.2p6, p9),
   but without a contract type the semantics may fix `ping`'s type as
   `void (int (*)[2])` at the first call, against which the second is
   undefined.
   expect: slice.call */
void ping(int (*)[]);
void (*getping(void))();
int main(void) {
  int a[2], b[3];
  void (*p)() = getping();
  p(&a);
  p(&b);
  return 0;
}
