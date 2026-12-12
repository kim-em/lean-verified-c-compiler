// overlap: outside (Spike/Lang.lean has no relational pointer comparison; `ptrEq` is the only pointer comparison)
// c11-expectation: every
// c11-cite: C11 6.5.8p5 ("In all other cases, the behavior is undefined"); MEMORY-SPIKE.md "Pointer equality never reveals"
/* Relational comparison of pointers to different objects. Not in the
   documented overlap: the spike language cannot express pointer `<`, so
   there is no spike verdict. The C11 expectation (UB in every execution,
   6.5.8p5) is recorded separately and the probe is not counted as an
   agreement or a disagreement. */
int main(void) {
  long x = 0, y = 0;
  return &x < &y;
}
