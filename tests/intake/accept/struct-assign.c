/* In the slice "structures and unions": structure assignment, where its
   value is discarded (an expression statement, a for loop's third clause,
   the left operand of a comma, a cast to void), on a path of comma
   operands and casts to void from the full expression's root, its
   operands with no store, call, builtin or volatile read, of structures of no
   padding byte whose members are integers, pointers, arrays and such
   structures: between globals, locals, members, array elements and
   objects through pointers, a structure assigned to itself, copies
   sequenced by a comma with a call that changes the source before them or
   the destination after them, and the swaps
   of a heap sort of records (original work, Apache-2.0). */
int putchar(int c);

struct rec { int key; unsigned val; };
struct pair { struct rec a; struct rec b; };
struct box { int n; int v[3]; char *s; long tag; };
struct bytes { char c[5]; };

struct rec g1 = { 3, 30 }, g2;
struct pair gp;
struct rec heap[9] = { {5, 50}, {1, 10}, {8, 80}, {2, 20}, {9, 90}, {3, 30}, {7, 70}, {4, 40}, {6, 60} };

static void put(unsigned v) {
  char d[12];
  int n = 0;
  do { d[n++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (n) putchar(d[--n]);
}

static void bump(struct rec *q) { q->key += 1; }

static void sift(struct rec *h, int i, int n) {
  for (;;) {
    int c = 2 * i + 1;
    struct rec t;
    if (c >= n) return;
    if (c + 1 < n && h[c + 1].key > h[c].key) c++;
    if (h[i].key >= h[c].key) return;
    t = h[i]; h[i] = h[c]; h[c] = t;
    i = c;
  }
}

static void sort(struct rec *h, int n) {
  int i;
  struct rec t;
  for (i = n / 2 - 1; i >= 0; i--) sift(h, i, n);
  for (i = n - 1; i > 0; i--) {
    t = *h, (void)(*h = h[i]), (void)(h[i] = t);
    sift(h, 0, i);
  }
}

int main(void) {
  struct rec r, *p = &r;
  struct box x = { 1, { 2, 3, 4 }, "box", 5 }, y;
  struct bytes b = { { 'a', 'b', 'c', 'd', 'e' } }, c;
  int i;
  g2 = g1;
  r = g2;
  r = r;
  *p = *p;
  gp.a = r;
  gp.b = gp.a;
  gp.b.key += 1;
  put((unsigned)gp.a.key); putchar(' '); put(gp.b.val); putchar(' '); put((unsigned)gp.b.key); putchar('\n');
  y = x;
  x.v[1] = 9;
  put((unsigned)y.v[1]); putchar(y.s[0]); put((unsigned)y.tag); putchar('\n');
  c = b;
  for (i = 0; i < 5; i++) putchar(c.c[i]);
  putchar('\n');
  bump(&g1), (void)(g2 = g1);
  g1.key = 9;
  g1 = g2, bump(&g1);
  put((unsigned)g2.key); putchar(' '); put((unsigned)g1.key); putchar('\n');
  for (i = 0; i < 3; heap[i] = heap[i + 1], i++) ;
  sort(heap, 9);
  for (i = 0; i < 9; i++) { if (i) putchar(' '); put((unsigned)heap[i].key); putchar(':'); put(heap[i].val); }
  putchar('\n');
  return 0;
}
