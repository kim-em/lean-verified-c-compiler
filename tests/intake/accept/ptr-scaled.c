/* Scaled pointer arithmetic whose address is used (original work,
   Apache-2.0): runtime indices, negative ones from a one-past pointer,
   at the element sizes the indexed lea encodes (1, 2, 4, 8) and at one
   it does not (12), and constant offsets (++, --, members). A failed
   check sets a bit of the exit status. */
struct trio { int a, b, c; };

long ls[4] = { 10, 20, 30, 40 };
short ss[4] = { 1, 2, 3, 4 };
int is[4] = { 5, 6, 7, 8 };
char cs[4] = { 'a', 'b', 'c', 'd' };
struct trio ts[3] = { { 1, 2, 3 }, { 4, 5, 6 }, { 7, 8, 9 } };

long at_long(long *p, long i) { return p[i]; }
int at_short(short *p, long i) { return p[i]; }
int at_int(int *p, long i) { return p[i]; }
int at_char(char *p, long i) { return p[i]; }
int at_trio(struct trio *p, long i) { return p[i].b; }

int main(void) {
  int bad = 0;
  long *lend = ls + 4;
  struct trio *tend = ts + 3;
  struct trio *t = tend;
  long m2 = -2;
  if (at_long(lend, m2) != 30) bad = bad | 1;
  if (at_long(ls, 3) != 40) bad = bad | 2;
  if (at_short(ss + 4, -1) != 4) bad = bad | 4;
  if (at_int(is + 4, -2) != 7) bad = bad | 8;
  if (at_char(cs + 4, -3) != 'b') bad = bad | 16;
  if (at_trio(tend, -1) != 8) bad = bad | 32;
  --t;
  if (t->c != 9) bad = bad | 64;
  --t;
  --t;
  if (t->a != 1 || t != ts) bad = bad | 64;
  {
    struct trio *old = t++;
    if (old != ts || old->c != 3 || t->b != 5) bad = bad | 128;
  }
  lend--;
  if (*lend != 40) bad = bad | 128;
  return bad;
}
