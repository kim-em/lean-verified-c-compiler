/* In the slice since docs/design/ENUMS.md E5a (original work,
   Apache-2.0): GCC `packed` enumerations of one byte, compared with gcc.
   `enum p`'s compatible type is `unsigned char`, `enum q`'s is
   `signed char` (a negative constant). One byte decoded both ways (the
   byte 0xff, stored through a character lvalue, reads as 255 through
   `enum p` and as -1 through `enum q`), a repeated read, static and
   automatic objects, an array and a member, a pointer, ++, -- and
   compound assignment, parameters, results and calls, a switch, and
   accesses through converted pointers: an `unsigned char` array
   written and read through `enum p *` (its compatible type, C17 6.5p7),
   and an `enum q` object's byte read through `unsigned char *`; the
   narrowing boundaries (255 + 1 is 0 in `enum p`, 127 + 1 is -128 in
   `enum q`, GCC's conversion), a store through `enum p *` with checked
   bytes on both sides, and a structure copy with a one-byte enumerated
   member between sentinels. Prints with putchar only. */
int putchar(int c);

enum __attribute__((packed)) p { PA = 1, PB = 200 };
enum __attribute__((packed)) q { QM = -1, QB = 100 };

struct rec { char tag; enum p a; enum q b[2]; };
struct sen { unsigned char lo; enum p mid; unsigned char hi; int w; };

enum p gp = PB;
static enum q gq[2] = { QM, QB };
static struct rec gr = { 7, PA, { QB, QM } };

static void put_u(unsigned long v) {
  char buf[20];
  int i = 0;
  do { buf[i++] = (char)('0' + v % 10); v /= 10; } while (v != 0);
  while (i > 0) putchar(buf[--i]);
}
static void put_l(long v) {
  if (v < 0) { putchar('-'); put_u(0UL - (unsigned long)v); } else put_u((unsigned long)v);
}
static void sp(void) { putchar(' '); }

static enum p nextp(enum p x) { return x + 1; }
static int take(enum q y, enum p x) { return y + x; }
static enum q backq(enum q y) { return y; }
static int which(enum q y) {
  switch (y) {
  case QM: return 1;
  case QB: return 2;
  default: return 0;
  }
}

int main(void) {
  union { unsigned char c; enum p a; enum q b; } u;
  enum p lp;
  enum q lq;
  unsigned char buf[4];
  struct sen s1, s2;
  enum p *pp;
  unsigned char *cp;
  int r1, r2;

  u.c = 0xff;
  put_l(u.a); sp(); put_l(u.b); sp();
  r1 = u.a; r2 = u.a; put_l(r1 == r2); sp();
  put_l(sizeof(enum p) + sizeof(enum q) + sizeof gr); sp();
  put_l(gp); sp(); put_l(gq[0]); sp(); put_l(gq[1]); sp();
  put_l(gr.tag + gr.a + gr.b[0] + gr.b[1]); sp();
  lp = PA; lp++; put_l(lp); sp();
  lq = QB; lq--; lq -= 100; put_l(lq); sp();
  lp = nextp(PB); put_l(lp); sp();
  put_l(take(QM, PB)); sp();
  put_l(backq(gq[0])); sp();
  put_l(which(gr.b[1]) * 10 + which(QB)); sp();
  buf[0] = 3; buf[1] = 4; buf[2] = 5; buf[3] = 6;
  pp = (enum p *)buf;
  pp[1] = PB;
  put_l(pp[0] + buf[1]); sp();
  put_l(buf[0] * 1000 + buf[2] * 10 + buf[3]); sp();
  lp = (enum p)255; lp++; put_l(lp); sp();
  lq = (enum q)127; lq += 1; put_l(lq); sp();
  s1.lo = 11; s1.mid = PB; s1.hi = 13; s1.w = -7;
  s2 = s1;
  put_l(s2.lo + s2.hi); sp(); put_l(s2.mid); sp(); put_l(s2.w); sp();
  lq = QM;
  cp = (unsigned char *)&lq;
  put_l(*cp); sp();
  gr.a = gp;
  put_l(gr.a);
  putchar('\n');
  return 0;
}
