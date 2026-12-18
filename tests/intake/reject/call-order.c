/* Outside the slice: a dereference of a pointer a call computes, with a
   write in a sibling made before the call (original work, Apache-2.0;
   decision 72). pick's body is indeterminately sequenced with x = 1
   (6.5.2.2p10). If pick runs first, it sees x == 0 and selects y, and
   nothing conflicts. If it runs after x = 1, it selects x; then x = 1
   precedes its body, and the compound assignment follows it, so this is
   defined in C17 and stores to x. The semantics treats that second
   execution's two accesses to x as unsequenced.
   expect: slice.call-order */
int x, y;
int *pick(void) { return x ? &x : &y; }
int main(void) { *pick() += (x = 1, 1); return x; }
