// overlap: outside (Spike/Lang.lean has only 64-bit integers; the integer promotions are the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.3.1.1p2 (unsigned char promotes to int, so 255 + 1 is 256); C/SemTestsInts promoted_narrow
/* unsigned char operands are added in int: 255 + 1 is 256, defined. */
int main(void) {
  unsigned char a = 255, b = 1;
  return a + b == 256;
}
