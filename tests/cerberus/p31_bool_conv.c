// overlap: outside (Spike/Lang.lean has only 64-bit integers; the C semantics' toBool is the subject, milestone 4)
// c11-expectation: none
// c11-cite: C17 6.3.1.2p1 (conversion to _Bool: 0 iff the value compares equal to 0); C/Sem toBool; tests/lean/BoolTests toBool_values
/* A conversion to _Bool compares with 0, it does not truncate: 256 and
   -1 convert to 1, 0 to 0. Defined: 1 + 1 + 0 + 10 is 12. */
int main(void) {
  int v = 256;
  _Bool a = v;
  _Bool b = (_Bool)-1;
  _Bool c = v - 256;
  return a + b + c + 10;
}
