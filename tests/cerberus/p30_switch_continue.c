// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.6.2 (continue goes to the loop, past the switch), 6.8.6.3 (break leaves the switch); C/SemTestsJump continue_skips_switch, break_leaves_switch
/* continue and break inside a switch inside a for loop: continue skips
   the rest of the loop body, break only leaves the switch. i = 0, 3 add
   101 each, i = 2 adds 110, i = 1 adds nothing: 312 (the exit status is
   312 mod 256 = 56). Not in the spike's overlap, so not counted. */
int main(void) {
  int r = 0;
  for (int i = 0; i < 4; i++) {
    switch (i) { case 1: continue; case 2: r += 10; break; default: r += 1; }
    r += 100;
  }
  return r;
}
