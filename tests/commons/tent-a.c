/* A tentative definition of g (C17 6.9.2p2), a common symbol under
   -fcommon, as in tent-b.c: the extension of C17 J.5.11 that Quake's
   headers rely on (#1077). */
int g;
int bump(void) { g += 2; return g; }
