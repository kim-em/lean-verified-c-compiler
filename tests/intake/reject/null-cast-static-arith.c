/* Outside the slice (original work, Apache-2.0); lvcc #1149 round 1,
   lean-c-frontend#494. In a static initialiser,
   (1 ? a : (void *)(void *)0) is a void * (C17 6.5.15p6;
   (void *)(void *)0 is no null pointer constant, 6.3.2.3p3), so + 1 is
   GNU arithmetic on void *, one byte: GCC's program exits 1. Before #494
   the frontend's fold (StaticInit.foldPtrCondsV) typed the conditional
   int * and gave 4. The intake refuses the void * arithmetic, so lean-cc
   never gives 4.
   expect: slice.expr */
int a[4];
static char *r = (char *)((1 ? a : (void *)(void *)0) + 1);
int main(void) { return (int)(r - (char *)a); }
