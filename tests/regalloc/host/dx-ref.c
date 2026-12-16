/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   The references for the hand-built Mx functions of
   DestructTests.dxUnit, for the host compiler's build in
   tests/regalloc-corpus.sh. */

/* swap2: swaps a and b n times, then returns a - 3 * b. */
long swap2(long n, long a, long b) {
  while (!(n < 1)) { long t = a; a = b; b = t; n = n - 1; }
  return a - 3 * b;
}

/* acyc: the parallel copy (p, r) := (q, p), then 1000 p + r. */
long acyc(long p, long q, long r) {
  (void)r;
  return 1000 * q + p;
}

/* brEdge: the true edge alone exchanges a and b. */
long brEdge(long c, long a, long b) {
  if (c < 1) return 10 * b + a;
  return 10 * a + b;
}

/* brBoth: both edges pass arguments to one block: (b, a) if c < 1, else
   (b, c), then 10 x + y. */
long brBoth(long c, long a, long b) {
  long x, y;
  if (c < 1) { x = b; y = a; } else { x = b; y = c; }
  return 10 * x + y;
}

/* twoBr: two branches into one block, each passing arguments on its
   true edge. */
long twoBr(long c, long a, long b) {
  if (c < 1) return 10 * b + a;
  if (c < 2) return 10 * a + c;
  return c;
}

/* selfMoves: a 32-bit move of a to itself clears its upper half. */
long selfMoves(long a, long b, long c) {
  (void)c;
  return (long)(a & 0xffffffffL) + b;
}

long swap2_ra(long n, long a, long b) { return swap2(n, a, b); }
long acyc_ra(long p, long q, long r) { return acyc(p, q, r); }
long brEdge_ra(long c, long a, long b) { return brEdge(c, a, b); }
long brBoth_ra(long c, long a, long b) { return brBoth(c, a, b); }
long twoBr_ra(long c, long a, long b) { return twoBr(c, a, b); }
long selfMoves_ra(long a, long b, long c) { return selfMoves(a, b, c); }
