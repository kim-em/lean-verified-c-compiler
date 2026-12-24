/* #1177: declares k as unsigned k(unsigned), which does not link as C with
   clink-k1.c's int k(int) (C17 6.2.7p2). */
unsigned k(unsigned);
int kk(void) { return (int)k(2u); }
