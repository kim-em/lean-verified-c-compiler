/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   The references for the hand-built Mx functions of
   RegallocTests.mxUnit, for the host compiler's build in
   tests/regalloc-corpus.sh. */
int ext(int);

/* swapper: swaps a and b n times, then returns a - 3 * b. */
long swapper(long n, long a, long b) {
  while (!(n < 1)) { long t = a; a = b; b = t; n = n - 1; }
  return a - 3 * b;
}

/* brArgs: the true edge alone passes a + 7, the false edge alone 5a. */
long brArgs(long c, long a, long b) {
  long x = a + 7, w = a * 5, z = b * 3 + b;
  if (c < 1) return x - z;
  return w + z + 100;
}

/* indy: calls ext through a register (Mx.callInd), a value live across
   the call. */
int indy(int x) {
  int a = x * 7;
  int r = ext(x + a);
  return r - a;
}

/* ldIdx: a load and a store through computed base and index registers. */
long ldIdx(long *p, long i) {
  long *q = p + 1;
  long j = i + 1;
  long v = q[j];
  q[j - 1] = v + 3;
  return v;
}
