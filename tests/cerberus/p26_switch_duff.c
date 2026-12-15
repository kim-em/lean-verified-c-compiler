// overlap: outside (Spike/Lang.lean has no switch, labels or goto; milestone 4 C semantics, VerifiedCCSpec/C/Step.lean)
// c11-expectation: none
// c11-cite: C17 6.8.4.2p4-5 (jump to the matching case label, here inside a do loop), 6.8.4.2p6 (fallthrough); C/SemTestsJump duff_case_in_loop
/* Duff's device: case labels inside a do loop in the switch body. The
   jump to `case 1` enters the loop body, the loop runs on and every label
   falls through. n = 5 gives 5 increments. Not in the spike's overlap, so
   not counted; the C17 expectation is defined behaviour, returning 5. */
int main(void) {
  int n = 5, count = 0, k = (n + 3) / 4;
  switch (n % 4) {
  case 0: do { count++;
  case 3:      count++;
  case 2:      count++;
  case 1:      count++;
          } while (--k > 0);
  }
  return count;
}
