/* Original work, Apache-2.0; issue #1437. As seven.c, with the direct
   call of ping jumped over: lowering removes it, so the code mentions
   ping nowhere, and the call through the pointer still reaches it. */
typedef void (*F)(int *, int *, int *, int *, int *, int *, int *);
void ping();
F get(void);
int main(void) {
  int a = 0, b = 0, c = 0, d = 0, e = 0, f = 0, g = 0;
  goto live;
  ping();
live:
  get()(&a, &b, &c, &d, &e, &f, &g);
  return g != 7;
}
