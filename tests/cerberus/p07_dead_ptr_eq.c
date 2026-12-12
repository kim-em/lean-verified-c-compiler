// spike-verdict: every
// spike-cite: Mem.PtrEq (every rule needs live operands); MemOpUndefined.ptrEq
/* Equality comparison of a pointer to a dead object. Spike: UB (PtrEq needs
   LivePtr for both operands; C11 6.2.4p2). */
int main(void) {
  long *p;
  { long x = 0; p = &x; }
  long y = 0;
  return p == &y;
}
