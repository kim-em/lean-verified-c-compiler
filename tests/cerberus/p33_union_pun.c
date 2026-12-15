// overlap: outside (Spike/Lang.lean has no structures or unions; the structures and unions slice is the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.5.2.3p3 and footnote 97 (a union member other than the last stored reinterprets its bytes), 6.2.6.1; C/SemTestsStructs union_pun_low_byte
/* Union type punning is defined: on x86-64 (little-endian) the first byte
   of 0x01020304 is 4. */
union u { unsigned i; unsigned char b[4]; };
int main(void) {
  union u v;
  v.i = 0x01020304u;
  return v.b[0] == 4;
}
