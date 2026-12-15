// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: every
// c11-cite: C17 6.7.9p10, 6.3.2.1p2 (v indeterminate); docs/C-SEMANTICS.md Step.switchUB; C/SemTestsJump switch_indet_ub
/* A switch on an uninitialised int: the controlling expression's value is
   indeterminate, so selecting a case is undefined. Not in the spike's
   overlap, so not counted. */
int main(void) {
  int v;
  switch (v) { case 0: return 1; default: return 2; }
}
