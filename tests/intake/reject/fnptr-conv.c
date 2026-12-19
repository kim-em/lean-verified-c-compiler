/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   conversion between pointers to two different function types (C17
   6.3.2.3p8 allows it; a call at a type incompatible with the
   function's is undefined, 6.5.2.2p9).
   expect: slice.conv */
static long inc(long x) { return x + 1; }
int main(void) {
  int (*p)(int) = (int (*)(int))inc;
  long (*q)(long) = (long (*)(long))p;
  return q(1) == 2 ? 0 : 1;
}
