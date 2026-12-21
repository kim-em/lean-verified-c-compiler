/* #1177: declares k as clink-k1.c defines it. */
int k(int);
int kk(void) { return k(2); }
