/* The other io.c (see a/io.c): main returns 3 + 4. */
int fa(void);
static int k(void) { return 4; }
int main(void) { return fa() + k(); }
