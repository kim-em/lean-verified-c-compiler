// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.4.2p5 (no matching case and no default: no part of the body runs); C/Step.lean switchSkip
/* A switch whose value matches no case label and that has no default
   label: none of the body runs, so r keeps its value 7. Not in the
   spike's overlap, so not counted. */
int main(void) {
  int r = 7, n = 9;
  switch (n) {
  case 1: r = 1;
  case 2: r = 2;
  }
  return r;
}
