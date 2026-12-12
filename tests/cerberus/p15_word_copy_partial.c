// spike-verdict: none
// spike-cite: Examples.word_copy_keeps_byte (value 42)
/* Word-wise copy of a partly initialised long, then read the initialised
   byte of the copy. Spike: defined, returns 42 (word_copy_keeps_byte). */
int main(void) {
  long a[2];
  unsigned char *c = (unsigned char *)a;
  c[0] = 42;
  a[1] = a[0];
  return ((unsigned char *)&a[1])[0];
}
