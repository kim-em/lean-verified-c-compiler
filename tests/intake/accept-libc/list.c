/* In the slice since milestone 4 (original work, Apache-2.0), linked with
   the C library only (tests/run.sh, accept-libc): calls of the C library's
   malloc (returning void *), free (taking one) and memset (taking and
   returning one) through <stdlib.h> and <string.h>, with the conversions between void * and the other
   pointer types (C17 6.3.2.3p1), implicit and cast, and null pointer
   constants, 0 and (void *)0. A linked list is built from malloc'd nodes,
   summed and freed; a structure is cleared by memset and copied by
   __builtin_memcpy (the C library's memcpy: memcpy.c).
   calls (one name per call site): malloc free free memset memset */
#include <stdlib.h>
#include <string.h>
int putchar(int c);

struct node { int v; struct node *next; };
struct pt { int x; long y; char c; };

/* A void * parameter and result: the identity, through a void *. */
static void *pass(void *p) { return p; }

/* A generic swap of two ints through void * (each converted back). */
static void swap_int(void *a, void *b) {
  int *x = a, *y = (int *)b;
  int t = *x; *x = *y; *y = t;
}

static struct node *push(struct node *h, int v) {
  struct node *n = malloc(sizeof *n);
  if (n == 0) return h;
  n->v = v;
  n->next = h;
  return n;
}

static void *nothing(void) { return (void *)0; }

static void digit(int d) { putchar('0' + d % 10); }

int main(void) {
  struct node *h = 0;
  for (int i = 1; i <= 5; i++) h = push(h, i);
  if (!h) return 1;
  int s = 0, len = 0;
  while (h) {
    struct node *n = h;
    s = s * 10 + n->v;
    len++;
    h = n->next;
    free(n);
  }
  if (s != 54321 || len != 5) return 2;
  free((void *)0); /* a no-op, C17 7.22.3.3p2 */

  /* Null pointers: 0, (void *)0, a void * result, and their comparisons. */
  void *v = nothing();
  int *ip = v;
  if (v != 0 || ip != (void *)0 || v) return 3;
  if (nothing() == (void *)0) digit(1);

  /* Round trips: int * -> void * -> int *, and through a call. */
  int a = 3, b = 4;
  v = &a;
  if ((int *)v != &a || pass(&a) != v || (int *)pass(v) != &a) return 4;
  swap_int(&a, &b);
  if (a != 4 || b != 3) return 5;

  /* A cast between object pointer types: the bytes of an int. */
  unsigned int u = 0x01020304u;
  unsigned char *bp = (unsigned char *)&u;
  digit(bp[0] + bp[3]);
  char *cp = (char *)(void *)&u;
  if ((unsigned char *)cp != bp) return 6;

  /* memset of a structure, and a copy by __builtin_memcpy. */
  struct pt p = { 1, 2, 3 }, q = { 7, 8, 9 };
  void *r = memset(&p, 0, sizeof p);
  if (r != &p || p.x != 0 || p.y != 0 || p.c != 0) return 7;
  __builtin_memcpy(&p, &q, sizeof q);
  if (p.x != 7 || p.y != 8 || p.c != 9) return 8;
  /* A nonzero memset: the int argument converted to unsigned char (C17
     7.24.6.1p2), only the first n bytes written. */
  unsigned char buf[4] = { 1, 2, 3, 4 };
  memset(buf, 0x1a5, 3);
  if (buf[0] != 0xa5 || buf[1] != 0xa5 || buf[2] != 0xa5 || buf[3] != 4) return 9;

  /* A struct pointer through void * and back. */
  void *pv = &q;
  struct pt *qp = pv;
  if (qp != &q) return 19;
  digit(qp->x + (int)qp->y);
  putchar('\n');
  return 0;
}
