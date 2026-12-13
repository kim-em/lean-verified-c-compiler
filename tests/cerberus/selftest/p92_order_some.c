// spike-verdict: some
// spike-cite: none; a self-test input of scripts/cerberus_witness.py, not a probe
/* The order of the two calls is unspecified (C11 6.5p3, 6.5.2.2p10): set
   first returns 1, dv first divides by zero. Cerberus must find both, so
   the run is `some` (tests/cerberus/selftest.sh). */
int x = 0;
int set(void) { x = 1; return 0; }
int dv(void) { return 1 / x; }
int main(void) { return set() + dv(); }
