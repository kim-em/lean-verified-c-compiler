/* As p03, but after the access through p picks the upper object, a copy q
   of p steps back into the lower one. Spike: UB in the executions where
   the objects are adjacent (the copy shares the pick, so q - 1 leaves the
   picked object: amb_copy_sub_only_ub); returns 0 otherwise. */
// spike-verdict: some
// spike-cite: SemTests.amb_copy_sub_only_ub
#include <stdint.h>
int main(void) {
  long x = 0, y = 0;
  long *lo, *hi;
  if ((uintptr_t)(&x + 1) == (uintptr_t)&y) { lo = &x; hi = &y; }
  else if ((uintptr_t)(&y + 1) == (uintptr_t)&x) { lo = &y; hi = &x; }
  else return 0;
  (void)hi;
  uintptr_t u = (uintptr_t)(lo + 1);
  long *p = (long *)u;
  long *q = p;
  *p = 11;
  long *r = q - 1;
  return (int)*r;
}
