// spike-verdict: none
// spike-cite: Examples.bytecopy_spike; Mem.Decode.ptrInts
/* Copy a pointer byte by byte through unsigned char, then dereference the
   copy. Spike: defined, returns 5 (byte reads expose x, ExposeFrags; the
   reassembled pointer gets x's provenance, Decode.ptrInts; bytecopy_spike). */
int main(void) {
  long x = 5;
  long *p = &x;
  long *q;
  unsigned char *s = (unsigned char *)&p;
  unsigned char *d = (unsigned char *)&q;
  for (unsigned long i = 0; i < sizeof p; i++)
    d[i] = s[i];
  return (int)*q;
}
