/* A foreign-only array of unknown size (issue #1207's PR 2, ledger
   193 a): no C unit defines a, and no declaration gives it a size, so
   its extent is the size of the object symbol the link selects for it
   (Correctness.ImageMem, Open.declsFit (f)). */
extern int a[];
int main(void) { return a[2]; }
