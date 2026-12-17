/* In the slice since milestone 4 (original work, Apache-2.0): void * and
   the conversions between it and the other pointer types (C17 6.3.2.3p1,
   p7), implicit and cast; null pointer constants, 0 and (void *)0; void *
   objects, parameters, results, comparisons and truth values; and void *
   arguments and results across the ABI, to and from the foreign component
   (accept-env/voidptr.c: an allocator of struct node objects and a byte
   fill). */
int putchar(int c);
void *pool_alloc(unsigned long n);
void pool_free(void *p);
void *fill(void *p, int c, unsigned long n);

struct node { int v; struct node *next; };
struct pt { int x; long y; char c; };

static void *pass(void *p) { return p; }

/* A generic swap of two ints through void *, converted back implicitly
   and by a cast. */
static void swap_int(void *a, void *b) {
  int *x = a, *y = (int *)b;
  int t = *x; *x = *y; *y = t;
}

static struct node *push(struct node *h, int v) {
  struct node *n = pool_alloc(sizeof *n);
  if (n == 0) return h;
  n->v = v;
  n->next = h;
  return n;
}

static void *nothing(void) { return (void *)0; }

static void *gv;
static void **gvp = &gv;
/* Static initialisers converting to and from void *: an address constant
   (C17 6.6p9) of another type, converted, and a void * converted back. */
static int ga = 6;
static void *gpa = &ga;
static int *gpi = (void *)&ga;
static struct node gn = { 2, 0 };
static void *gpn = &gn;

static void digit(int d) { putchar('0' + d % 10); }

int main(void) {
  /* The static initialisers, before any assignment. */
  if (gpa != &ga || gpi != &ga || *(int *)gpa != 6 || *gpi != 6) return 10;
  struct node *gp = gpn;
  if (gp->v != 2 || gpn != (void *)&gn) return 11;
  struct node *h = 0;
  for (int i = 1; i <= 5; i++) h = push(h, i);
  if (!h) return 1;
  int s = 0, len = 0;
  while (h) {
    struct node *n = h;
    s = s * 10 + n->v;
    len++;
    h = n->next;
    pool_free(n);
  }
  if (s != 54321 || len != 5) return 2;
  digit(len);

  /* Null pointers: 0, (void *)0, a void * result, and their comparisons. */
  void *v = nothing();
  int *ip = v;
  if (v != 0 || ip != (void *)0 || v) return 3;
  if (nothing() == (void *)0) digit(1);

  /* Round trips: int * -> void * -> int *, through a call and an object
     of type void * reached by a void **. */
  int a = 3, b = 4;
  v = &a;
  if ((int *)v != &a || pass(&a) != v || (int *)pass(v) != &a) return 4;
  *gvp = v;
  if (gv != &a || *(int *)*gvp != 3) return 5;
  swap_int(&a, &b);
  if (a != 4 || b != 3) return 6;

  /* A cast between object pointer types: the bytes of an int. */
  unsigned int u = 0x01020304u;
  unsigned char *bp = (unsigned char *)&u;
  digit(bp[0] + bp[3]);
  char *cp = (char *)(void *)&u;
  if ((unsigned char *)cp != bp) return 7;

  /* A structure filled through a void * by the foreign component, and a
     copy by __builtin_memcpy. */
  struct pt p = { 1, 2, 3 }, q = { 7, 8, 9 };
  void *r = fill(&p, 0, sizeof p);
  if (r != &p || p.x != 0 || p.y != 0 || p.c != 0) return 8;
  __builtin_memcpy(&p, &q, sizeof q);
  if (p.x != 7 || p.y != 8 || p.c != 9) return 9;

  /* A struct pointer through void * and back. */
  void *pv = &q;
  struct pt *qp = pv;
  _Bool t = pv;
  digit(qp->x + (int)qp->y + t);
  putchar('\n');
  return 0;
}
