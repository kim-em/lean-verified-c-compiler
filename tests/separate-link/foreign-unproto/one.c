/* Original work, Apache-2.0; issue #1437. The checked unit: `ping` is
   declared without a prototype and called directly with no argument
   (dormant), and reached through the pointer env-one.c's `get` returns,
   with one argument, a defined call (C17 6.5.2.2p6, 6.7.6.3p15). */
typedef void (*F)(int *);
void ping();
F get(void);
int main(void) { int x = 0; if (x) ping(); get()(&x); return x != 5; }
