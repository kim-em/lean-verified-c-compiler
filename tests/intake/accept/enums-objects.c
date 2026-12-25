/* In the slice since docs/design/ENUMS.md E3-i (original work,
   Apache-2.0): objects of multi-byte enumerated types, compared with gcc.
   Automatic and static scalars and arrays (a designated initialiser at a
   nonzero index), loads and stores, ++, -- and compound assignment, the
   conversions to and from integer types and to and from double (a cast
   truncating toward zero), compound assignment computed in double
   (C17 6.5.16.2p3: `c += 2.75` converts the sum back toward zero, 6.3.1.4p1,
   and is the stored value), an enumerated member of a structure and of a
   union of its own size, a pointer to an enumerated object and to an
   array of them, and a structure reached through a pointer member whose
   member is enumerated. One enumeration is compatible with unsigned int
   (`enum colour`) and one with int (`enum delta`, a negative constant).
   A K&R definition takes a
   pointer to a structure with an enumerated member (formerly
   tests/intake/reject/knr-enum-member.c). Parameters, results and calls
   of enumerated type are in since E3-ii (tests/intake/accept/enum-to-float.c,
   retmem-enum-param.c); no signature here holds one. Prints with putchar
   only. */
int putchar(int c);

enum colour { RED, GREEN, BLUE, WHITE = 7 };
enum delta { DOWN = -2, STAY = 0, UP = 3 };

enum colour g = BLUE;
enum colour row[4] = { [2] = WHITE };
static enum delta steps[3] = { DOWN, STAY, UP };

struct cell { int x; enum colour c; enum delta d[2]; };
union word { enum colour c; unsigned u; };
struct inner { enum colour k; };
struct outer { struct inner *p; };

static struct inner in0 = { GREEN };
static struct outer out0 = { &in0 };

static void digit(int d) {
  if (d < 0) { putchar('-'); d = -d; }
  putchar('0' + d % 10);
}

static int knr(p) struct cell *p; { return p->c + p->d[1]; }

static int sum(int n) {
  int s = 0;
  for (int i = 0; i < n; i++) s += row[i];
  return s;
}

int main(void) {
  enum colour c = GREEN;
  enum delta d = DOWN;
  digit(c); digit(d); digit(g);
  c++; digit(c);
  c--; c += 2; digit(c);
  d -= 1; digit(d);
  digit(row[0]); digit(row[2]); digit(sum(4) % 10);
  digit(steps[0] + steps[2]);
  double x = c;
  digit((int)(x * 2.0));
  enum colour t = (enum colour)2.9;
  digit(t);
  enum delta u = (enum delta)-1.5;
  digit(u);
  putchar('\n');
  struct cell k = { 1, WHITE, { DOWN, UP } };
  k.c = BLUE;
  k.d[0] = UP;
  digit(k.c); digit(k.d[0] + k.d[1]); digit(knr(&k));
  union word w = { WHITE };
  w.u = 1; digit(w.c);
  w.c = BLUE; digit((int)w.u);
  enum colour *p = &row[1];
  *p = GREEN; digit(row[1]);
  enum colour (*q)[4] = &row;
  digit((*q)[2]);
  digit(out0.p->k);
  out0.p->k = WHITE; digit(in0.k);
  unsigned v = g; digit((int)v);
  g = (enum colour)(v + 4); digit(g);
  c = GREEN; digit(c += 2.75); digit(c);
  d = DOWN; digit(d += 0.75); digit(d);
  putchar('\n');
  return 0;
}
