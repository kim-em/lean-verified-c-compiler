/* Original work, Apache-2.0; issue #1437. The foreign object for
   seven.c, compiled by gcc. */
typedef void (*F)(int *, int *, int *, int *, int *, int *, int *);
void ping(int *a, int *b, int *c, int *d, int *e, int *f, int *g) { *a = 1; *g = 7; }
F get(void) { return ping; }
