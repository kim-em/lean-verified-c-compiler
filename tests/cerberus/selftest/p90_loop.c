// spike-verdict: none
// spike-cite: none; a self-test input of scripts/cerberus_witness.py, not a probe
/* Loops forever, so the watchdog must fire (tests/cerberus/selftest.sh). */
int main(void) {
  for (;;) {}
}
