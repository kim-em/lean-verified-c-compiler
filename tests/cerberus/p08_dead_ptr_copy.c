// spike-verdict: none
// spike-cite: Step for assign (evalExpr copies the pointer value); MemOpUndefined.ptrEq/ptrToInt only for uses
/* Copying (not using) a pointer to a dead object. Spike: defined, returns 0
   (assign copies the value; MEMORY-SPIKE.md: copies of indeterminate values
   are defined, uses are not). */
int main(void) {
  long *p, *q;
  { long x = 0; p = &x; }
  q = p;
  (void)q;
  return 0;
}
