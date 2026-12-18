/* Decision 50, C2c: `unused` is used (`C.usedSyms` is syntactic) but
   only by unreachable code, which the compiler drops, so the link gives
   it no address. The image check refuses the image, as it did before
   C2c: the contract the driver derives for it (`CUnit.foreignOf`) has no
   foreign definition; `Open.declsFit` (c) asks an address of it too. */
int unused(void);

int main(void) {
  return 4;
  return unused();
}
