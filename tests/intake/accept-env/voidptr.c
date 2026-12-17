/* Foreign component of accept/voidptr.c (original work, Apache-2.0): an
   allocator handing out the elements of a static array of the unit's
   struct node (so each object it returns has that declared type, C17
   6.5p6), whose free only counts the pointers it is given that are ones it
   handed out (pool_freed: the count, or -1 after any other pointer), and a
   byte fill, using no C library
   function. The fill stores through a volatile pointer, so that gcc does
   not turn its loop into a call of memset. */
struct node { int v; struct node *next; };
static struct node pool[8];
static unsigned long used;

void *pool_alloc(unsigned long n) {
  if (n > sizeof pool[0] || used == sizeof pool / sizeof pool[0]) return 0;
  return &pool[used++];
}

static int freed, bad;

void pool_free(void *p) {
  for (unsigned long i = 0; i < used; i++)
    if (p == &pool[i]) { freed++; return; }
  bad = 1;
}

int pool_freed(void) { return bad ? -1 : freed; }

void *fill(void *p, int c, unsigned long n) {
  volatile unsigned char *b = p;
  for (unsigned long i = 0; i < n; i++) b[i] = (unsigned char)c;
  return p;
}
