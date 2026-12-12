/* Integer-to-pointer cast of an address computed from an exposed object's
   address, landing on a neighbouring object that was never exposed (y is
   8 bytes below x in Cerberus's layout; in the spike, ux - 8 lies in no
   exposed block's range in any placement). Spike: UB in every execution
   (IntToPtr.none: empty provenance; the store has no Resolve rule;
   Examples.int_root_unexposed for "an unexposed block is found by no
   integer"). Distinguishes PNVI-ae(-udi) from PNVI-plain. */
// spike-verdict: every
// spike-cite: Mem.IntToPtr.none, Mem.Resolve; Examples.int_root_unexposed
#include <stdint.h>
int main(void) {
  long x = 1, y = 2;
  uintptr_t ux = (uintptr_t)&x;
  long *p = (long *)(ux - sizeof(long));
  *p = 5;
  return (int)y;
}
