// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.6.1 (a backward goto out of a block ends its objects' lifetimes, 6.2.4p6, and re-entering creates new ones); C/SemTestsJump goto_out_frees
/* A backward goto out of a block and in again: y's first instance ends at
   the jump, the block is entered anew, and the second pass returns 3
   without reading y. Not in the spike's overlap, so not counted. */
int main(void) {
  int r = 0, i = 0;
back:
  {
    int y;
    if (i == 0) { y = 7; i = 1; goto back; }
    r = 3;
  }
  return r;
}
