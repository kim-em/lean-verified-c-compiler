/* Original work, Apache-2.0. Calls of a variadic definition whose
   trailing arguments overflow the argument registers (varargs-defs PR 1a;
   docs/design/SLICES.md, Variadic definitions): the named parameters are
   two INTEGER ones around a double, and a call passes twelve more
   INTEGER arguments, the last eight in the overflow area O at the
   caller's stack pointer (psABI 3.2.3, 3.5.7), and seven more doubles,
   filling the eight vector registers (the slice passes at most eight
   SSE arguments, Slice.checkVaArgs, so none reaches O). The callee reads no trailing
   argument (the varargs builtins are outside the slice); its result,
   from its named parameters, must be gcc's, as must the caller's
   variables live across the calls. */
int putchar(int);

long vfix(int a, double d, int b, ...) {
  return 1000L * a + (long)(d * 4.0) + b;
}

/* A static variadic definition and a caller whose only call is to it,
   with no trailing argument: the caller keeps its outgoing area for the
   overflow area all the same (callsVa), with no other call to need it. */
static int vone(int a, ...) {
  return a + 1;
}

static int only_va(int x) {
  return vone(x) * 2;
}

/* Seven named INTEGER parameters: the seventh is the first stack
   argument, at the bottom of the caller's outgoing area (psABI 3.2.3),
   and the first trailing INTEGER argument is the next eightbyte. The
   callee returns the seventh named one, so a prologue that loaded it
   from the trailing argument's eightbyte would print 999 here. */
static long vseven(long a, long b, long c, long d, long e, long f, long g, ...) {
  return g;
}

static void put_long(long v) {
  char buf[24];
  int n = 0;
  if (v < 0) {
    putchar('-');
    v = -v;
  }
  do {
    buf[n++] = (char)('0' + v % 10);
    v /= 10;
  } while (v != 0);
  while (n > 0)
    putchar(buf[--n]);
  putchar('\n');
}

int main(void) {
  long keep = 77;
  long r = vfix(3, 2.5, 4, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
                1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0);
  put_long(r);
  r = vfix(-2, 0.25, 9, 1.5, 100L, 2.5, (char)5, 3.5, 200L, 4.5, 300L,
           5.5, 400L, 6.5, 500L, 7.5, 600L, 700L, 800L, (short)9, 1000L, 1100L);
  put_long(r);
  r = vfix(5, 1.0, 6);
  put_long(r);
  put_long(keep);
  put_long(only_va(20));
  put_long(vseven(1, 2, 3, 4, 5, 6, 7, 999L, 998L));
  return 0;
}
