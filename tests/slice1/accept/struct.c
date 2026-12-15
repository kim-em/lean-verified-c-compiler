/* In the slice "structures and unions": the System V layout (padding,
   alignment, sizeof, _Alignof, offsetof), structure- and union-typed
   globals with static initialisers (designated, nested, arrays of
   structures, the address of a global), locals with initialisers,
   members of members, arrays of structures, union type punning
   (reading another member of an initialised union included), and padding
   kept by member stores (original work, Apache-2.0). */
#include <stddef.h>
int putchar(int c);

struct pt { char c; int x; long y; short s; };
struct in { int a; struct pt p; int b[2]; };
union u { unsigned i; unsigned char b[4]; unsigned short h[2]; };
union view { struct pt s; unsigned char b[sizeof(struct pt)]; };

struct pt g = { .y = 3, .c = 'z' };
struct pt ga[3] = { [2] = { 1, 2, 3, 4 }, [0].x = 7 };
union u gu = { .b = { 1, 2 } };
static struct pt sg = { 9 };
struct nest { struct pt a; struct pt *p; } gn = { { 1 }, &g };
struct in gi;
struct pt *gp = &ga[1];

static unsigned long h = 1469598103934665603UL;

static void mix(unsigned long v) {
  h = (h ^ v) * 1099511628211UL;
}

static void hex(unsigned long v) {
  int i = 60;
  while (i >= 0) {
    unsigned d = (unsigned)(v >> i) & 15u;
    putchar(d < 10 ? '0' + d : 'a' + (d - 10));
    i -= 4;
  }
  putchar('\n');
}

static long sum(struct pt *p) { return p->c + p->x + p->y + p->s; }

static void bump(struct in *q, int k) {
  q->p.x += k;
  q->b[1]++;
  (*q).a = q->p.x * 2;
}

int main(void) {
  struct pt l = { 1, 2, 3, 4 };
  struct pt z = { .s = 5 };
  struct pt ar[2] = { { 1 }, [1].y = 8 };
  union u lu = { 0x01020304u };
  struct in li = { 1, { 2, 3 }, { 4 } };
  union view w = { { 0 } };
  union u pu = { .b = { 7 } };
  int i = 0;
  /* Layout. */
  mix(sizeof(struct pt)); mix(_Alignof(struct pt)); mix(sizeof(struct in)); mix(_Alignof(union u));
  mix(offsetof(struct pt, x)); mix(offsetof(struct pt, y)); mix(offsetof(struct pt, s));
  mix(offsetof(struct in, p)); mix(offsetof(struct in, b)); mix(sizeof(union u)); mix(sizeof ga);
  mix(sizeof gn); mix(offsetof(struct nest, p));
  /* Initialised globals and locals. */
  mix(sum(&g)); mix(sum(&ga[0])); mix(sum(&ga[2])); mix(gu.i); mix(sg.c); mix(gn.p->y + gn.a.c);
  mix(sum(&l)); mix(sum(&z)); mix(sum(&ar[0])); mix(sum(&ar[1])); mix(li.a + li.p.c + li.p.x + li.b[0] + li.b[1]);
  mix(pu.i); mix(pu.h[1]);
  /* Stores through pointers and members of members. */
  gp->x = 11; mix(ga[1].x); gp++; gp->s = 12; mix(ga[2].s);
  bump(&gi, 3); bump(&gi, 4); mix(gi.a); mix(gi.p.x); mix(gi.b[1]);
  bump(&li, 1); mix(li.a); mix(li.b[1]);
  /* Union type punning (C17 6.5.2.3p3, footnote 97). */
  mix(lu.b[0]); mix(lu.b[3]); mix(lu.h[1]); lu.b[1] = 0xff; mix(lu.i);
  gu.h[1] = 0x1234; mix(gu.i);
  /* A member store leaves the padding bytes as they were. */
  while (i < (int)sizeof w) { w.b[i] = (unsigned char)(i + 100); i++; }
  w.s.c = 1; w.s.x = 2; w.s.s = 3;
  mix(w.b[0]); mix(w.b[1]); mix(w.b[2]); mix(w.b[3]); mix(w.b[4]); mix(w.b[22]); mix(w.b[23]); mix(w.s.y);
  i = 0;
  while (i < 3) { ga[i].y = i * 10; i++; }
  mix(ga[0].y + ga[1].y + ga[2].y);
  hex(h);
  return (int)(h & 63);
}
