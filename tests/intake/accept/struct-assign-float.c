/* In the slice "structures and unions": structure assignment of
   structures with float and double members, at any depth and in arrays,
   none with a padding byte: a vertex of a three-float array and three
   floats, a vertex of six ints, a flag and a float, a record of a double,
   two vertices, a two-double array and a long, and structures of one
   float and of three, of 4 and 12 bytes; copied between globals, locals,
   array elements and through pointers. Each copy is checked to keep the
   object's bytes (the chain through g element by element), read through character views of the structures (the
   pinned profile's byte copy, docs/PROFILE.md; C17 6.2.6.1p4 lets the
   bytes be read so), a negative zero and a quiet NaN of a nondefault
   payload included (a float array's elements are compared through these
   views alone, as no expression reaches one); the scalar members compare
   equal to the values stored, and the NaN unequal to itself (original
   work, Apache-2.0). */
int putchar(int c);

typedef float vec3_t[3];
struct pt { float x, y, z; };
struct vert { vec3_t pos; struct pt p; };
struct fvert { int v[6]; int flags; float reserved; };
struct rec { double w; struct vert v[2]; double dv[2]; long n; };
struct one { float f; };

struct vert g[4];
struct fvert fv[3];
struct rec ra, rb;
struct rec r0 = { 0.1875, { { { 0.25f, 4.0f, -1.0f }, { 5.0f, 6.0f, 7.0f } } }, { -6.5, 1e300 }, 42 };
struct one o1, o2;
struct pt t1, t2;

/* The bytes of two objects of n bytes agree. */
static int same(unsigned char *a, unsigned char *b, int n) {
  int i;
  for (i = 0; i < n; i++) if (a[i] != b[i]) return 0;
  return 1;
}

static void copy(struct vert *out, struct vert *in) { *out = *in; }

int main(void) {
  struct vert v, w;
  struct vert zv = { { 0.5f, -2.0f, 3.25f }, { 0.0f, 0.0f, 0.0f } };
  unsigned char *q;
  float zero = 0.0f;
  int i;
  v = zv;
  putchar(same((unsigned char *)&v, (unsigned char *)&zv, (int)sizeof v) ? 'a' : '?');
  v.p.x = 1.5f; v.p.y = -zero;
  /* p.z, at byte 20: the quiet NaN 0x7fc00001, not the default 0xffc00000 */
  q = (unsigned char *)&v;
  q[20] = 0x01; q[21] = 0x00; q[22] = 0xc0; q[23] = 0x7f;
  g[0] = v;
  /* each element differs from v before it is copied, and is compared
     with its destination before the next changes it back */
  for (i = 1; i < 4; i++) {
    g[i - 1].p.x = (float)(10 * i);
    g[i] = g[i - 1];
    putchar(same((unsigned char *)&g[i], (unsigned char *)&g[i - 1], (int)sizeof v) && g[i].p.x == (float)(10 * i) ? 'b' : '?');
    g[i].p.x = 1.5f;
  }
  copy(&w, &g[3]);
  putchar(same((unsigned char *)&w, (unsigned char *)&v, (int)sizeof v) ? 'b' : '?');
  q = (unsigned char *)&w;
  putchar(q[20] == 0x01 && q[21] == 0x00 && q[22] == 0xc0 && q[23] == 0x7f ? 'b' : '?');
  putchar(same((unsigned char *)&w, (unsigned char *)&zv, 12) ? 'c' : '?');
  putchar(w.p.x == 1.5f ? 'd' : '?');
  putchar(w.p.y == 0.0f && 1.0f / w.p.y < 0.0f ? 'e' : '?');
  putchar(w.p.z != w.p.z ? 'f' : '?');
  putchar('\n');
  fv[0].v[5] = 7; fv[0].flags = 3; fv[0].reserved = 2.375f;
  fv[2] = fv[0];
  putchar(same((unsigned char *)&fv[2], (unsigned char *)&fv[0], (int)sizeof fv[0]) ? 'g' : '?');
  putchar(fv[2].v[5] == 7 && fv[2].flags == 3 && fv[2].reserved == 2.375f ? 'h' : '?');
  putchar('\n');
  ra = r0;
  putchar(same((unsigned char *)&ra, (unsigned char *)&r0, (int)sizeof r0) ? 'i' : '?');
  ra.v[1] = w;
  putchar(same((unsigned char *)&ra.v[1], (unsigned char *)&w, (int)sizeof w) ? 'i' : '?');
  rb = ra;
  putchar(same((unsigned char *)&rb, (unsigned char *)&ra, (int)sizeof ra) ? 'i' : '?');
  ra.v[1].p.x = 9.0f;
  putchar(rb.w == 0.1875 && rb.v[0].p.z == 7.0f && rb.v[1].p.x == 1.5f && rb.n == 42 ? 'j' : '?');
  putchar(same((unsigned char *)&rb.v[0], (unsigned char *)&r0.v[0], (int)sizeof r0.v[0]) &&
          same((unsigned char *)&rb + 56, (unsigned char *)&r0 + 56, 16) ? 'k' : '?'); /* dv, at byte 56 */
  putchar('\n');
  o1.f = -0.75f;
  o2 = o1;
  t1.x = 1.0f; t1.y = 2.5f; t1.z = -4.0f;
  t2 = t1;
  putchar(same((unsigned char *)&o2, (unsigned char *)&o1, (int)sizeof o1) && o2.f == -0.75f ? 'l' : '?');
  putchar(same((unsigned char *)&t2, (unsigned char *)&t1, (int)sizeof t1) && t2.z == -4.0f && t2.y == 2.5f ? 'm' : '?');
  putchar('\n');
  return 0;
}
