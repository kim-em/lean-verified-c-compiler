// spike-verdict: every
// spike-cite: MemOpUndefined.ptrToInt (needs LivePtr)
/* Pointer-to-integer conversion of a pointer to a dead object. Spike: UB
   (MemOpUndefined.ptrToInt requires LivePtr). */
#include <stdint.h>
int main(void) {
  long *p;
  { long x = 0; p = &x; }
  uintptr_t i = (uintptr_t)p;
  return (int)(i & 1);
}
