/* #1177: declares k as clink-k1.c defines it, and calls the registry unit
   aux (VerifiedCC/Target/ImageUnits.lean), which no C unit defines. */
int k(int);
void aux(void);
int kk(void) { aux(); return k(2); }
