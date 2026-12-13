/* Byte-wise copy (through unsigned char) of one past the end of the lower
   of two adjacent exposed objects; the copy may access the upper object,
   which the original could not. Spike: defined in every execution;
   returns 7 when adjacent, 0 otherwise (MEMORY-SPIKE.md, Pointers through
   bytes; Decode.ptrInts then IntToPtr.two; SemTests.held_deref for the
   pick). */
// spike-verdict: none
// spike-cite: MEMORY-SPIKE.md "Pointers through bytes"; SemTests.held_deref
#include <stdint.h>
int main(void) {
  long x = 0, y = 0;
  long *lo, *hi;
  if ((uintptr_t)(&x + 1) == (uintptr_t)&y) { lo = &x; hi = &y; }
  else if ((uintptr_t)(&y + 1) == (uintptr_t)&x) { lo = &y; hi = &x; }
  else return 0;
  long *p = lo + 1;
  long *q;
  unsigned char *s = (unsigned char *)&p;
  unsigned char *d = (unsigned char *)&q;
  for (unsigned long i = 0; i < sizeof p; i++)
    d[i] = s[i];
  *q = 7;
  return (int)*hi;
}
