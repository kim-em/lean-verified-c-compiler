/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for the hand-built functions of DestructTests.dxUnit
   (tests/regalloc-corpus.sh): each destructed directly and, under the
   suffix _ra, allocated then destructed, as compileUnit emits them
   (dx-ref.c in the host build). */
#include <stdio.h>
#define FUNCS(S) \
  long swap2##S(long, long, long); long acyc##S(long, long, long); \
  long brEdge##S(long, long, long); long brBoth##S(long, long, long); \
  long twoBr##S(long, long, long); \
  long selfMoves##S(long, long, long);
FUNCS()
FUNCS(_ra)
#define RUN(S) \
  printf("%ld %ld %ld %ld\n", swap2##S(0, 5, 1), swap2##S(1, 5, 1), swap2##S(4, 5, 1), swap2##S(7, -2, 9)); \
  printf("%ld %ld\n", acyc##S(3, 7, 11), acyc##S(-4, 2, 0)); \
  printf("%ld %ld %ld\n", brEdge##S(0, 1, 2), brEdge##S(1, 1, 2), brEdge##S(-5, 3, -8)); \
  printf("%ld %ld %ld %ld\n", brBoth##S(0, 1, 2), brBoth##S(3, 1, 2), brBoth##S(-5, 3, -8), brBoth##S(7, 4, 5)); \
  printf("%ld %ld %ld %ld\n", twoBr##S(0, 1, 2), twoBr##S(1, 4, 5), twoBr##S(5, 4, 5), twoBr##S(-3, 6, 7)); \
  printf("%ld %ld\n", selfMoves##S(0x100000005L, 2, 0), selfMoves##S(-1, 1, 0));
int main(void) {
  RUN()
  RUN(_ra)
  return 0;
}
