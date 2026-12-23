/* Original work, Apache-2.0; issue #1437. The foreign object for one.c,
   compiled by gcc. */
typedef void (*F)(int *);
void ping(int *p) { *p = 5; }
F get(void) { return ping; }
