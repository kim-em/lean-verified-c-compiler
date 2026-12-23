/* Original work, Apache-2.0; issue #1437. As one.c, with seven INTEGER
   arguments through the pointer: beyond the link model's six. */
typedef void (*F)(int *, int *, int *, int *, int *, int *, int *);
void ping();
F get(void);
int main(void) {
  int a = 0, b = 0, c = 0, d = 0, e = 0, f = 0, g = 0;
  if (a) ping();
  get()(&a, &b, &c, &d, &e, &f, &g);
  return g != 7;
}
