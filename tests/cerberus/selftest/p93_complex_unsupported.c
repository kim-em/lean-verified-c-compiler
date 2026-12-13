// spike-verdict: none
// spike-cite: none; a self-test input of scripts/cerberus_witness.py, not a probe
/* Valid C11 (6.2.5p11) that Cerberus rejects (`_Complex` types), so the
   run is `unsupported` (tests/cerberus/selftest.sh). */
int main(void) {
  _Complex double z = 0;
  return z == 0 ? 0 : 1;
}
