/* In the slice "structures and unions": structure assignment of
   structures with float and double members, at any depth and in arrays,
   none with a padding byte: a vertex of a three-float array and three
   floats, a vertex of six ints, a flag and a float, a record of a double,
   two vertices and a long, and structures of one float and of three, of
   4 and 12 bytes; copied between globals, locals, array elements and
   through pointers. Each copy keeps the object representation (C17
   6.2.6.1p4), read through character views of the structures, a negative
   zero and a NaN included, and the values compare equal exactly
   (original work, Apache-2.0). */
int putchar(int c);

typedef float vec3_t[3];
struct pt { float x, y, z; };
struct vert { vec3_t pos; struct pt p; };
struct fvert { int v[6]; int flags; float reserved; };
struct rec { double w; struct vert v[2]; long n; };
struct one { float f; };

struct vert g[4];
struct fvert fv[3];
struct rec ra, rb;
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
  float zero = 0.0f;
  int i;
  v = zv;
  v.p.x = 1.5f; v.p.y = -zero; v.p.z = zero / zero;
  g[0] = v;
  for (i = 1; i < 4; i++) g[i] = g[i - 1];
  copy(&w, &g[3]);
  putchar(same((unsigned char *)&w, (unsigned char *)&v, (int)sizeof v) ? 'a' : '?');
  putchar(w.p.x == 1.5f ? 'b' : '?');
  putchar(w.p.y == 0.0f && 1.0f / w.p.y < 0.0f ? 'c' : '?');
  putchar(w.p.z != w.p.z ? 'd' : '?');
  putchar('\n');
  fv[0].v[5] = 7; fv[0].flags = 3; fv[0].reserved = 2.375f;
  fv[2] = fv[0];
  putchar(same((unsigned char *)&fv[2], (unsigned char *)&fv[0], (int)sizeof fv[0]) ? 'e' : '?');
  putchar(fv[2].v[5] == 7 && fv[2].flags == 3 && fv[2].reserved == 2.375f ? 'f' : '?');
  putchar('\n');
  ra.w = 0.1875; ra.v[1] = w; ra.n = 42;
  rb = ra;
  putchar(same((unsigned char *)&rb, (unsigned char *)&ra, (int)sizeof ra) ? 'g' : '?');
  ra.v[1].p.x = 9.0f;
  putchar(rb.w == 0.1875 && rb.v[1].p.x == 1.5f && rb.n == 42 ? 'h' : '?');
  putchar('\n');
  o1.f = -0.75f;
  o2 = o1;
  t1.x = 1.0f; t1.y = 2.5f; t1.z = -4.0f;
  t2 = t1;
  putchar(same((unsigned char *)&o2, (unsigned char *)&o1, (int)sizeof o1) && o2.f == -0.75f ? 'i' : '?');
  putchar(same((unsigned char *)&t2, (unsigned char *)&t1, (int)sizeof t1) && t2.z == -4.0f && t2.y == 2.5f ? 'j' : '?');
  putchar('\n');
  return 0;
}
