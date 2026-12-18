/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for call.c (tests/regalloc-corpus.sh): defines the external
   functions, which clobber what the ABI lets them, and prints the
   results, and those of the functions of RegallocTests.mxUnit
   (mx-ref.c in the host build).

   %al at a call out: `ext` is a stub that ORs the incoming %al into
   `ext_al`, counts the call in `ext_calls` and jumps to `ext_impl`. The
   compiled code zeroes %al before every call (Frame.alZero), so every
   call of `ext` must see 0: the calls of the printed results (`kept`'s
   and `nested`'s direct ones, through Compile.compileUnit, and `indy`'s
   indirect one, Mx.callInd) are checked as a batch, then `kept(4)`
   (two calls) and `indy(2)` (one) with exact counts. Before each call
   %rax holds what the caller's code left there (a copy of an argument,
   a sum, an earlier call's result), generally not 0. The host build
   (-DREF_BUILD) makes no such promise for a call with a prototype, so
   only the compiled build checks it. */
#include <stdio.h>
int kept(int);
long loop(long);
int nested(int, int);
long swapper(long, long, long);
int indy(int);
long brArgs(long, long, long);
long ldIdx(long *, long);
static volatile long sink;
/* The bitwise OR of the %al every call of `ext` saw, and the number of
calls, since they were last cleared. */
volatile unsigned char ext_al;
volatile int ext_calls;
__asm__(".text\n"
        ".globl ext\n"
        "ext:\n"
        "  orb %al, ext_al(%rip)\n"
        "  incl ext_calls(%rip)\n"
        "  jmp ext_impl\n");
__attribute__((used)) int ext_impl(int v) {
  long junk[8];
  for (int i = 0; i < 8; i++) junk[i] = v * i + sink;
  sink = junk[v & 7];
  return v * 5 - 7;
}
long extl(long i, long k) { sink = i ^ k; return i * 10 + k; }
int main(void) {
  int kp[3] = {kept(0), kept(4), kept(-9)};
  printf("%d %d %d\n", kp[0], kp[1], kp[2]);
  printf("%ld %ld %ld\n", loop(0), loop(1), loop(7));
  printf("%d %d\n", nested(3, 11), nested(-2, 6));
  int ip[3] = {indy(2), indy(-3), indy(40)};
  printf("%d %d %d\n", ip[0], ip[1], ip[2]);
  printf("%ld %ld %ld\n", brArgs(0, 5, 2), brArgs(1, 5, 2), brArgs(-4, -30, 9));
  printf("%ld %ld %ld %ld\n", swapper(0, 5, 1), swapper(1, 5, 1), swapper(4, 5, 1), swapper(7, -2, 9));
  long arr[6] = {10, 20, 30, 40, 50, 60};
  long v1 = ldIdx(arr, 0), v2 = ldIdx(arr, 3);
  printf("%ld %ld %ld %ld %ld %ld %ld %ld\n", v1, v2, arr[0], arr[1], arr[2], arr[3], arr[4], arr[5]);
#ifndef REF_BUILD
  /* Every call of ext so far (kept, nested, indy) saw %al = 0. */
  if (ext_al != 0 || ext_calls == 0) {
    fprintf(stderr, "call-main: %d calls of ext saw %%al bits %#x\n", ext_calls, (unsigned)ext_al); return 1;
  }
  /* kept calls ext twice, indy once. */
  ext_al = 0; ext_calls = 0;
  int k = kept(4);
  if (ext_al != 0 || ext_calls != 2) {
    fprintf(stderr, "call-main: kept's %d calls of ext saw %%al bits %#x\n", ext_calls, (unsigned)ext_al); return 1;
  }
  ext_al = 0; ext_calls = 0;
  int y = indy(2);
  if (ext_al != 0 || ext_calls != 1) {
    fprintf(stderr, "call-main: indy's %d calls of ext saw %%al bits %#x\n", ext_calls, (unsigned)ext_al); return 1;
  }
  if (k != kp[1] || y != ip[0]) { fprintf(stderr, "call-main: kept(4), indy(2) gave %d %d\n", k, y); return 1; }
#endif
  return 0;
}
