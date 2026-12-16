/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for call.c (tests/regalloc-corpus.sh): defines the external
   functions, which clobber what the ABI lets them, and prints the
   results, and those of RegallocTests.swapper and indy (mx-ref.c in
   the host build). */
#include <stdio.h>
int kept(int);
long loop(long);
int nested(int, int);
long swapper(long, long, long);
int indy(int);
long brArgs(long, long, long);
static volatile long sink;
int ext(int v) {
  long junk[8];
  for (int i = 0; i < 8; i++) junk[i] = v * i + sink;
  sink = junk[v & 7];
  return v * 5 - 7;
}
long extl(long i, long k) { sink = i ^ k; return i * 10 + k; }
int main(void) {
  printf("%d %d %d\n", kept(0), kept(4), kept(-9));
  printf("%ld %ld %ld\n", loop(0), loop(1), loop(7));
  printf("%d %d\n", nested(3, 11), nested(-2, 6));
  printf("%d %d %d\n", indy(2), indy(-3), indy(40));
  printf("%ld %ld %ld\n", brArgs(0, 5, 2), brArgs(1, 5, 2), brArgs(-4, -30, 9));
  printf("%ld %ld %ld %ld\n", swapper(0, 5, 1), swapper(1, 5, 1), swapper(4, 5, 1), swapper(7, -2, 9));
  return 0;
}
