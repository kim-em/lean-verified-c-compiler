// overlap: outside (Spike/Lang.lean has only 64-bit integers; the C semantics' intArith after the promotions is the subject, milestone 4)
// c11-expectation: every
// c11-cite: C17 6.3.1.1p2 (unsigned short promotes to int), 6.5p5 (signed overflow); C/SemTestsInts promoted_narrow
/* Two unsigned shorts are multiplied in int after the integer
   promotions; 65535 * 65535 overflows int, so every execution is
   undefined, although both operands are unsigned. */
int main(void) {
  unsigned short a = 65535, b = 65535;
  int r = a * b;
  return r != 0;
}
