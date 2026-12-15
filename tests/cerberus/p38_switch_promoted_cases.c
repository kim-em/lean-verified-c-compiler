// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.4.2p5 (the controlling expression is promoted, and each case value converted to the promoted type); C/Step.lean selectCase
/* An unsigned char of value 255 is promoted to the int 255: it does not
   match `case -1` (an int constant, -1 after conversion to int), and it
   matches `case 255`. The result is 2. Not in the spike's overlap, so not
   counted. */
int main(void) {
  unsigned char c = 255;
  switch (c) {
  case -1: return 1;
  case 255: return 2;
  }
  return 3;
}
