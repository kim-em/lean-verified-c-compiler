/* Accepted (original work, Apache-2.0); PR #978 review round 3. A
   neighbour of tests/intake/driver-reject/alignof-comma.c with no comma:
   GNU __alignof__ of the pointee of a long *, which GCC 11 and 14 fold
   to 8, as the pinned frontend does. (The nearer neighbour through a
   cast, __alignof__(*(char *)p), is tests/intake/accept/alignof-cast.c.)
   expect-exit: 8 */
long *p;
int main(void) { return __alignof__(*p); }
