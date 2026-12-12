// spike-verdict: none
// spike-cite: Examples.reuse_spike (both objects at 0x1FE8: value 1 permitted)
/* Reuse of a dead stack slot: two block-scope objects of successive loop
   iterations may have the same address. Spike: defined (reuse_spike, both
   at 0x1FE8); the result is 0 or 1 depending on placement. */
#include <stdint.h>
int main(void) {
  uintptr_t a[2];
  for (int i = 0; i < 2; i++) {
    char x[8];
    a[i] = (uintptr_t)&x;
  }
  return a[0] == a[1];
}
