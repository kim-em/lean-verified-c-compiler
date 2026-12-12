// spike-verdict: every
// spike-cite: MEMORY-SPIKE.md "Pointer equality never reveals" (C11 6.5.8p5); no relational pointer op in Spike/Lang.lean
/* Relational comparison of pointers to different objects.
   Spike: UB (documented, C11 6.5.8p5; the spike has no relational pointer
   operation, MEMORY-SPIKE.md, Pointer equality never reveals). */
int main(void) {
  long x = 0, y = 0;
  return &x < &y;
}
