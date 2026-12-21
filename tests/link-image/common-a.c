/* A common definition of g (-fcommon's `int g;`, here by attribute),
   which common-b.c also defines as a common: the link merges them. */
int g __attribute__((common));
int bump(void) { g += 2; return g; }
