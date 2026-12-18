/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE.

   Driver for call.c (tests/regalloc-corpus.sh): defines the external
   functions, which clobber what the ABI lets them, and prints the
   results, and those of the functions of RegallocTests.mxUnit
   (mx-ref.c in the host build).

   %al at a call out: `ext` is a stub that ORs the incoming %al into
   `ext_al`, counts the call and jumps to `ext_impl`; `kept_al` and `indy_al` enter `kept` (a direct
   call of `ext`, through Compile.compileUnit) and `indy` (an indirect
   one, Mx.callInd) with %al = 0xab and the upper bits of %rax set.
   The compiled code zeroes %al before every call (Frame.alZero), so
   `ext` must see 0; the host build (-DREF_BUILD) makes no such promise
   for a call with a prototype, so only the compiled build checks it. */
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
int kept_al(int);
int indy_al(int);
__asm__(".text\n"
        ".globl ext\n"
        "ext:\n"
        "  orb %al, ext_al(%rip)\n"
        "  incl ext_calls(%rip)\n"
        "  jmp ext_impl\n"
        "kept_al:\n"
        "  movabsq $0x123456789abcdeab, %rax\n"
        "  jmp kept\n"
        "indy_al:\n"
        "  movabsq $0x123456789abcdeab, %rax\n"
        "  jmp indy\n");
__attribute__((used)) int ext_impl(int v) {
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
  long arr[6] = {10, 20, 30, 40, 50, 60};
  long v1 = ldIdx(arr, 0), v2 = ldIdx(arr, 3);
  printf("%ld %ld %ld %ld %ld %ld %ld %ld\n", v1, v2, arr[0], arr[1], arr[2], arr[3], arr[4], arr[5]);
#ifndef REF_BUILD
  /* kept calls ext twice, indy once; every call must see %al = 0. */
  ext_al = 0; ext_calls = 0;
  int k = kept_al(4);
  if (ext_al != 0 || ext_calls != 2) {
    fprintf(stderr, "call-main: kept's %d calls of ext saw %%al bits %#x\n", ext_calls, (unsigned)ext_al); return 1;
  }
  ext_al = 0; ext_calls = 0;
  int y = indy_al(2);
  if (ext_al != 0 || ext_calls != 1) {
    fprintf(stderr, "call-main: indy's %d calls of ext saw %%al bits %#x\n", ext_calls, (unsigned)ext_al); return 1;
  }
  if (k != kept(4) || y != indy(2)) { fprintf(stderr, "call-main: kept_al/indy_al gave %d %d\n", k, y); return 1; }
#endif
  return 0;
}
