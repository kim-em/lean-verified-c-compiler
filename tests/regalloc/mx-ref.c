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

/* indy: calls ext through a register (Mx.callInd), a value live across
   the call. */
int indy(int x) {
  int a = x * 7;
  int r = ext(x + a);
  return r - a;
}
