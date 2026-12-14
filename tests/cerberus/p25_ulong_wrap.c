// overlap: outside (Spike/Lang.lean has only signed integers; unsigned arithmetic is the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.2.5p9 (unsigned arithmetic is modulo 2^N); C/SemTestsInts overflow_64
/* 0 - 1 in unsigned long wraps to ULONG_MAX: defined, and its top
   nibble is 15. */
int main(void) {
  unsigned long x = 0;
  x = x - 1;
  return (int)(x >> 60);
}
