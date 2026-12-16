/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for call.c (tests/regalloc-corpus.sh): defines the external
   functions, which clobber what the ABI lets them, and prints the
   results. */
#include <stdio.h>
int kept(int);
long loop(long);
int nested(int, int);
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
  return 0;
}
