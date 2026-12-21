/* A tentative definition of g, common under -fcommon, as in
   common-tent-b.c: the C17 J.5.11 extension Quake's headers rely on. */
int g;
int bump(void) { g += 2; return g; }
