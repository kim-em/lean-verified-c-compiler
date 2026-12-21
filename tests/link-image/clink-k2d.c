/* #1177: declares k as unsigned k(unsigned) and nothing else: no code or
   data, and still checked against clink-k1.c's int k(int). */
unsigned k(unsigned);
