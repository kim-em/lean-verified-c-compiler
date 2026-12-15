// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.4.2p7 (the jump skips the initialiser, so x is indeterminate: 6.2.4p6 gives an indeterminate value at entry, 6.8p3 initialises only when the declaration is reached), 6.2.6.2 (int has no trap representations here, so reading x yields an unspecified value, 3.19.3); 6.3.2.1p2 does not apply (x is declared with an initialiser); Frontend/Slice1.lean casePastInit
/* The jump to `case 1` skips the initialisation of x, which is then
   indeterminate (6.8.4.2p7's example). 6.3.2.1p2 makes reading an
   uninitialised automatic object undefined only for one not declared with
   an initialiser, and x is declared with one; int has no trap
   representations, so C17 reads an unspecified value, and so does
   Cerberus (Unspecified). This semantics is stricter: returning an
   indeterminate value is undefined here (`Step.Passable`, an explicit
   restriction, docs/C-SEMANTICS.md *Restrictions*, 2), and the first
   slice refuses such a switch anyway (slice1.jump-init), so no compiled
   program skips an initialiser. Not in the spike's overlap, so not
   counted. */
int main(void) {
  int n = 1;
  switch (n) {
    int x = 5;
  case 1:
    return x;
  }
  return 0;
}
