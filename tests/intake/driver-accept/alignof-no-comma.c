/* Accepted (original work, Apache-2.0); PR #978 review round 3. The
   nearest neighbour of tests/intake/driver-reject/alignof-comma.c with
   no comma: GNU __alignof__ of the pointee of a pointer converted from
   long *, which GCC 11 and 14 fold to 8, as the pinned frontend does
   (lean-c-frontend#356).
   expect-exit: 8 */
long *p;
int main(void) { return __alignof__(*(char *)p); }
