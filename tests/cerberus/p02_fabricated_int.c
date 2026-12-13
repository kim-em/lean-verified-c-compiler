// spike-verdict: every
// spike-cite: Mem.IntToPtr.none, Mem.Resolve (no rule for empty provenance)
/* Dereference of a pointer cast from an integer that no exposed object
   contains. Spike: UB at the load (IntToPtr.none gives empty provenance;
   Resolve has no rule for it). */
#include <stdint.h>
int main(void) {
  long *p = (long *)(uintptr_t)0x10;
  return (int)*p;
}
