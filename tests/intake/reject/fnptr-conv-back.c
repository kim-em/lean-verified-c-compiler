/* Outside the slice until fn-ptr F3b (original work, Apache-2.0): a
   conversion of a function pointer object's value to a pointer to
   another function type (C17 6.3.2.3p8), here back to the function's
   own type, so the call is defined. Its one cast is the one refusal;
   fnptr-conv.c converts a designator's decay.
   expect: slice.conv */
static long inc(long x) { return x + 1; }
int main(void) {
  long (*l)(long) = inc;
  int (*p)(int) = 0;
  p = p ? p : 0;
  long (*q)(long) = (long (*)(long))p;
  q = q ? q : l;
  return q(1) == 2 ? 0 : 1;
}
