/* A strong definition of g, compiled with -fno-common beside tent-a.c
   compiled with -fcommon: the link resolves g to it (C17 6.9.2p2,
   J.5.11). */
int g = 1;
int bump(void);
int main(void) { return bump() == 3 && g == 3 ? 0 : 1; }
