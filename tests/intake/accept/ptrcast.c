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

int main(void) {
  struct span s = { 3, 5 };
  fill((byte *)buf, &s, 7);
  int sum = 0;
  for (int i = 0; i < 32; i++)
    sum += buf[i];
  if (sum != 35 || buf[2] != 0 || buf[3] != 7 || buf[7] != 7 || buf[8] != 0) return 1;
  int x = 41;
  byte *b = buf;
  if (!same(&x, &s, &b) || x != 42 || s.count != 6 || b != buf + 1) return 2;
  return 42;
}
