// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.4.2p7 (the example: a jump into the scope of an object past its declaration), 6.2.4p6, 6.8p3; C/Step.lean Enter
/* The jump to `case 1` enters the scope of t past its declaration, which
   has no initialiser (the first slice accepts this, and refuses an
   initialised declaration there, slice1.jump-init); t is assigned before
   it is read, so the result is 4. Not in the spike's overlap, so not
   counted. */
int main(void) {
  int n = 1;
  switch (n) {
    int t;
  case 1:
    t = 4;
    return t;
  }
  return 0;
}
