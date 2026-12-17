/* Outside the slice: a dereference of a pointer a call computes, with a
   write in a sibling made before the call (original work, Apache-2.0;
   decision 72). C17 sequences x = 1 before pick's body, and the compound
   assignment after it (6.5.2.2p10), so this is defined and stores to x;
   the semantics treats the two accesses to x as unsequenced.
   expect: slice.call-order */
int x, y;
int *pick(void) { return x ? &x : &y; }
int main(void) { *pick() += (x = 1, 1); return x; }
