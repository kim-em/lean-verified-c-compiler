/* Decision 50, C2c: `unused` is declared and never used, so the units'
   interface does not list it (`Open.extNamesOf`), the link gives it no
   address, and the image check passes. Returns 4. */
int unused(void);

int main(void) {
  return 4;
}
