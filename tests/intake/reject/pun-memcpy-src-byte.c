/* Outside the slice (original work, Apache-2.0); the slice.pun read
   lift. A memcpy source operand that is the address of a byte of a
   pointer object written inline, &((unsigned char *)&q)[0] (c17-143): an
   address taken, not a read in place, so slice.pun refuses it.
   expect: slice.pun */
int f(void) {
  int a[65];
  a[0] = 42;
  int *p = a, *q = a + 64;
  __builtin_memcpy(&p, &((unsigned char *)&q)[0], 1);
  return *p;
}
