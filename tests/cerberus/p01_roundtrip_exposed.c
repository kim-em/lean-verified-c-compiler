// spike-verdict: none
// spike-cite: Mem.PtrToInt (exposes), Mem.IntToPtr.one; Examples.exposed_spike
/* Pointer -> integer -> pointer round trip of an exposed object.
   Spike: defined, returns 2 (PtrToInt exposes; IntToPtr.one finds the
   unique exposed live block). */
#include <stdint.h>
int main(void) {
  long x = 1;
  uintptr_t i = (uintptr_t)&x;
  long *p = (long *)i;
  *p = 2;
  return (int)x;
}
