/* Outside the slice (original work, Apache-2.0); the slice.pun read
   lift. A byte store into a function pointer object written inline,
   ((unsigned char *)&p)[sizeof p - 1] = 0 (c17-152): a store, not a read
   in place, so slice.pun refuses it.
   expect: slice.pun */
typedef int (*F)(int);
static int inc(int x) { return x + 1; }
int g(void) {
  F p = inc;
  ((unsigned char *)&p)[sizeof p - 1] = 0;
  return p(43);
}
