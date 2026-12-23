/* A strong definition of g, compiled with -fno-common beside tent-a.c
   compiled with -fcommon, whose tentative definition of g is a common
   symbol (C17 6.9.2p2 makes it a definition; J.5.11 names the
   extension): GNU ld's rule for a common symbol and a regular definition
   of one name resolves g to this one. t is a tentative definition of this
   unit's own, an ordinary definition under the unit's -fno-common. */
int g = 1;
int t;
int bump(void);
int main(void) { return bump() == 3 && g == 3 && t == 0 ? 0 : 1; }
