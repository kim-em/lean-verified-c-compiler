// spike-verdict: every
// spike-cite: Mem.Resolve (needs a live block)
/* Dereference of a pointer to a dead object. Spike: UB (Resolve needs a live
   block). */
int main(void) {
  long *p;
  { long x = 3; p = &x; }
  return (int)*p;
}
