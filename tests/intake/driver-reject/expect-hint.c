/* Refused by the driver (original work, Apache-2.0); issue #358: the
   pinned lean-c-frontend drops the expected value of __builtin_expect,
   where GCC 11 and 14 evaluate it, so its store to h would be lost (the
   program exits 0 under GCC; elaborated, h stays 0 and it would exit 1).
   Its neighbour driver-accept/expect-hint-neighbour.c, with a constant
   hint, compiles.
   expect: driver.expect-hint */
long h;
int main(void) {
  long x = 1;
  if (__builtin_expect(x, (h = 1, 1L))) h += 2;
  return h != 3;
}
