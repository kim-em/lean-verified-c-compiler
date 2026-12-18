/* Outside the slice (original work, Apache-2.0; decision 72): a pointer
   made by __builtin_memcpy from an integer's bytes, with each pointer
   operand cast to char * first (Claude review of PR #279, round 22).
   The cast below the conversion to void * does not hide the pointer's
   storage (Slice.memcpyChainOk). Without the refusal, y and z would
   load integer bytes with an integer-to-pointer provenance, ambiguous
   between one past a and &b[0] when b is placed just after a and both
   are exposed (docs/C-SEMANTICS.md, Restrictions, 3), and since #440
   PR 2 y < z is then 0 (Mem.SameObj.ambLink); with b placed before a
   (as GCC 11.5 places them at -O2) and no other live, exposed object
   starting where a ends, both are one past a, and y < z is 0 by the
   block rule (with such an object, ambLink again gives 0). GCC 11.5 returns 0 either way. The refusal stays
   until #440 PR 3.
   expect: slice.ptr-bytes */
int a[1], b[1];
int main(void) {
  int *p = a + 1, *y, *z;
  unsigned long n, m;
  __builtin_memcpy(&n, (char *)&p, sizeof n);
  m = n;
  __builtin_memcpy((char *)&y, &m, sizeof m);
  __builtin_memcpy((char *)&z, &m, sizeof m);
  return y < z;
}
