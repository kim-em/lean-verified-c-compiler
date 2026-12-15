// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: every
// c11-cite: C17 6.8.6.1 (goto into a block), 6.2.4p6 and 6.7.9p10 (x indeterminate: its initialiser is not reached), 6.3.2.1p2; docs/C-SEMANTICS.md Step.condUB
/* A goto into a block past the declaration `int x = 1;`: the initialiser
   is not executed, x's value is indeterminate, and branching on it is
   undefined (in our semantics any use other than a copy). Not in the
   spike's overlap, so not counted. */
int main(void) {
  goto in;
  {
    int x = 1;
  in:
    if (x) return 1;
    return 0;
  }
}
