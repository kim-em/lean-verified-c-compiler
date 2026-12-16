/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Compiled by the allocator's pipeline (tests/regalloc-corpus.sh):
   values live across external calls, the calls' results used, a loop
   carrying registers around a call. (Calls through function pointers
   are outside the slice; RegallocTests.indy, in Mx, makes one.) The driver, host/call-main.c, prints
   the results; the same program built by the host compiler gives the
   expected output. */
int ext(int);
long extl(long, long);

int kept(int x) {
  int a = x * 3;
  int b = ext(x + 1);
  int c = ext(b);
  return a + b * 2 - c;
}

long loop(long n) {
  long s = 0;
  long k = 1;
  for (long i = 0; i < n; i = i + 1) {
    long t = extl(i, k);
    s = s + t * k;
    k = k + 2;
  }
  return s + k;
}

int nested(int x, int y) {
  int p = x - y;
  int q = ext(ext(x) + p);
  return p * q + ext(y);
}

