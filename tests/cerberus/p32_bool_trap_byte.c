// overlap: outside (Spike/Lang.lean has no _Bool chunk; the C semantics' Decode.bool is the subject, milestone 4)
// c11-expectation: every
// c11-cite: C17 6.2.6.1p5 (reading a non-value representation by an lvalue of a non-character type is undefined), 6.2.5p2 and the psABI (a _Bool's values are the bytes 0 and 1); C/Mem Decode.bool
/* A byte 2 written into a _Bool through unsigned char, then read as
   _Bool: 2 is not a representation of a _Bool value, so the read is
   undefined. */
int main(void) {
  _Bool b = 0;
  unsigned char *p = (unsigned char *)&b;
  *p = 2;
  return b;
}
