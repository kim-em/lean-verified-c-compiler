// overlap: outside (Spike/Lang.lean has no division; the C semantics' intArith is the subject, milestone 4)
// c11-expectation: every
// c11-cite: C17 6.5.5p6 (the quotient LLONG_MIN / -1 is not representable); C/SemTestsInts llong_min_div_ub
/* LLONG_MIN / -1 overflows long long: undefined in every execution. */
int main(void) {
  long long a = -9223372036854775807LL - 1;
  long long b = -1;
  return (int)(a / b);
}
