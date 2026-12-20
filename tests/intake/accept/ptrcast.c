/* In the slice (original work, Apache-2.0): a cast of a pointer to its
   own type, which the frontend makes an identity cast conversion and the
   semantics keeps the value of (C17 6.5.4p5, 6.3p2; C.Conv.castPtr,
   #808). Older C code carries such redundant casts, Quake's span
   drawers among them: ((byte *)pdest)[u] for a byte *pdest. */
typedef unsigned char byte;

struct span { int u, count; };

static byte buf[32];

/* A span fill, written as Quake's d_edge.c writes it. */
static void fill(byte *pdest, struct span *span, byte pix) {
  int u = span->u, u2 = span->u + span->count - 1;
  for (; u <= u2; u++)
    ((byte *)pdest)[u] = pix;
}

/* Identity casts of an int pointer, a pointer to a structure, and a
   pointer to pointer, read and written through, and compared. */
static int same(int *p, struct span *s, byte **pp) {
  int *q = (int *)p;
  *(int *)q += 1;
  ((struct span *)s)->count += 1;
  *(byte **)pp = (byte *)*pp + 1;
  return (int *)p == q;
}

/* Identity casts of the other pointee families, and of a null and a
   one-past pointer, compared with the original and read through; and one
   in a static initializer (C17 6.6p7, p9). */
union pun { int i; unsigned char c; };
static int a = 5;
static int *sp = (int *)&a;

static int more(void) {
  union pun u = { 9 };
  union pun *up = &u;
  void *v = buf;
  const int *cp = &a;
  int rows[2][3];
  rows[0][1] = 2;
  int (*rp)[3] = rows;
  double d = 1.5;
  double *dp = &d;
  float f = 2.5f;
  float *fp = &f;
  int *np = 0;
  int *e = rows[0] + 3;
  if (sp != &a || *(int *)sp != 5) return 1;
  if (((union pun *)up)->i != 9 || (void *)v != buf) return 2;
  if (*(const int *)cp != 5 || (const int *)cp != &a) return 3;
  if ((*(int (*)[3])rp)[1] != 2 || (int (*)[3])rp != rows) return 4;
  if (*(double *)dp != 1.5 || *(float *)fp != 2.5f) return 5;
  if ((int *)np != 0 || (int *)e != rows[0] + 3) return 6;
  return 0;
}

int main(void) {
  struct span s = { 3, 5 };
  fill((byte *)buf, &s, 7);
  for (int i = 0; i < 32; i++)
    if (buf[i] != (i >= 3 && i <= 7 ? 7 : 0)) return 1;
  int x = 41;
  byte *b = buf;
  if (!same(&x, &s, &b) || x != 42 || s.count != 6 || b != buf + 1) return 2;
  if (more() != 0) return 3;
  return 42;
}
