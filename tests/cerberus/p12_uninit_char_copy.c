// spike-verdict: none
// spike-cite: Mem.Decode (u8 of undef yields undef); Mem.encode undef
/* Copying an uninitialised byte of an object through unsigned char.
   Spike: defined, returns 0 (character reads of undef yield an
   indeterminate value, which may be stored). */
int main(void) {
  unsigned char buf[2];
  unsigned char *p = buf;
  p[1] = p[0];
  return 0;
}
