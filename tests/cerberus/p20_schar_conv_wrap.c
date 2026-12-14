// overlap: outside (Spike/Lang.lean has only 64-bit integers; the C semantics' convInt is the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.3.1.3p3 (out-of-range conversion to a signed type: implementation-defined); docs/PROFILE.md, Integers (modulo 2^N); C/SemTestsInts conv_signed_mod
/* An out-of-range conversion to signed char is implementation-defined,
   not undefined: no execution is undefined. The value (-56 under the
   profile's modulo choice) is Cerberus's implementation's to choose. */
int main(void) {
  int v = 200;
  signed char c = v;
  return c + 100;
}
