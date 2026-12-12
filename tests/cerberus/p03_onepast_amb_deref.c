/* One past the end of one object vs the start of an adjacent one (both
   exposed, in either order). The cast is ambiguous and the access picks
   the object that starts there.
   Spike: defined in every execution; returns 11 when the objects are
   adjacent, 0 otherwise (SemTests: amb_cast, amb_deref). */
// spike-verdict: none
// spike-cite: SemTests.amb_cast, SemTests.amb_deref
#include <stdint.h>
int main(void) {
  long x = 0, y = 0;
  long *lo, *hi;
  if ((uintptr_t)(&x + 1) == (uintptr_t)&y) { lo = &x; hi = &y; }
  else if ((uintptr_t)(&y + 1) == (uintptr_t)&x) { lo = &y; hi = &x; }
  else return 0;
  uintptr_t u = (uintptr_t)(lo + 1);
  long *p = (long *)u;
  *p = 11;
  return (int)*hi;
}
