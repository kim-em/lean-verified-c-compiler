/* The second common definition of g (see common-a.c); main sees bump's
   store through its own g. */
int g __attribute__((common));
int bump(void);
int main(void) { g = 3; return bump() == 5 && g == 5 ? 0 : 1; }
