// overlap: outside (Spike/Lang.lean has no shifts; the C semantics' intArith is the subject, milestone 4)
// c11-expectation: every
// c11-cite: C17 6.5.7p3 (shift by at least the width of the promoted left operand); C/SemTestsInts shift_64
/* A shift of a long by 64, its width: undefined in every execution. */
int main(void) {
  long x = 1;
  int n = 64;
  return (int)(x << n);
}
