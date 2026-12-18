/* Outside the slice (original work, Apache-2.0; decision 72): a pointer
   made by __builtin_memcpy from an integer's bytes, with each pointer
   operand cast to char * first (Claude review of PR #279, round 22).
   The cast below the conversion to void * does not hide the pointer's
   storage (Slice.memcpyChainOk). Without the refusal, y and z would
   load integer bytes with an integer-to-pointer provenance that is
   ambiguous between one past a and &b[0] (docs/C-SEMANTICS.md,
   Restrictions, 3), so y < z would be undefined here, where TS 6010's
   user disambiguation defines it (GCC 11.5 returns 0).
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
