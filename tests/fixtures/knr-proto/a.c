/* Copyright (c) 2026 Lean FRO, LLC.
   Released under the Apache License 2.0; see LICENSE and NOTICE. */
/* Old-style definitions fixture, unit A: calls unit B's external
   definitions without a prototype through prototypes of its own, which
   convert the arguments to the parameter types (C17 6.5.2.2p7). Each
   prototype agrees with the definition: no ellipsis, as many parameters,
   each compatible with the promoted type of the definition's (6.7.6.3p15,
   6.2.7p2; the driver's link check, C.Linked.WF.knrProto). Compiled by
   lean-cc through the verified pipeline (tests/run.sh). */
int putchar(int c);
unsigned long scale(unsigned long v, int *k);
int zero(void);
long diff(long a, long b);
double half(double x);
long vdiff(long a, unsigned b);

static void print_ulong(unsigned long v) {
  if (v >= 10) print_ulong(v / 10);
  putchar('0' + (int)(v % 10));
}

int main(void) {
  int k = 8;
  /* 6 is converted to unsigned long by the prototype; diff's
     parameters swapped would negate its result. */
  print_ulong(scale(6, &k));
  putchar('\n');
  print_ulong((unsigned long)diff(100, 58));
  putchar('\n');
  /* A double argument, in %xmm0 (an SSE parameter of a K&R definition). */
  print_ulong((unsigned long)half(42.0));
  putchar('\n');
  /* A K&R definition's volatile parameters (#1679), called
     through a prototype. 9000000000 is above UINT32_MAX, so narrowing the
     long to 32 bits changes the result, and 3000000000 is above INT_MAX,
     so it must convert to long as unsigned. The difference observed is
     wrong under either error and under both. */
  print_ulong((unsigned long)vdiff(9000000000L, 3000000000u));
  putchar('\n');
  return zero();
}
