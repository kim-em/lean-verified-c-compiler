/* In the slice "structures and unions": structure assignment of
   structures with float and double members, at any depth and in arrays,
   none with a padding byte: a vertex of three floats (an array member,
   copied whole), a vertex of six ints, a flag and a float, and a record
   of a double, two vertices and a long, copied between globals, locals,
   array elements and through pointers; a float member's value, a negative
   zero and a NaN included, is copied as it is (original work,
   Apache-2.0). */
int putchar(int c);

typedef float vec3_t[3];
struct pt { float x, y, z; };
struct vert { vec3_t pos; struct pt p; };
struct fvert { int v[6]; int flags; float reserved; };
struct rec { double w; struct vert v[2]; long n; };

struct vert g[4];
struct fvert fv[3];
struct rec ra, rb;

static void put(unsigned v) {
  char d[12];
  int n = 0;
  do { d[n++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (n) putchar(d[--n]);
}

static void copy(struct vert *out, struct vert *in) { *out = *in; }

int main(void) {
  struct vert v, w;
  float zero = 0.0f;
  int i;
  v.p.x = 1.5f; v.p.y = -zero; v.p.z = zero / zero;
  g[0] = v;
  for (i = 1; i < 4; i++) g[i] = g[i - 1];
  copy(&w, &g[3]);
  putchar(w.p.x == 1.5f ? 'a' : '?');
  putchar(w.p.y == 0.0f && 1.0f / w.p.y < 0.0f ? 'b' : '?');
  putchar(w.p.z != w.p.z ? 'c' : '?');
  putchar('\n');
  fv[0].v[5] = 7; fv[0].flags = 3; fv[0].reserved = 2.25f;
  fv[2] = fv[0];
  put((unsigned)fv[2].v[5]); putchar(' '); put((unsigned)fv[2].flags); putchar(' ');
  put((unsigned)(fv[2].reserved * 4.0f)); putchar('\n');
  ra.w = 0.125; ra.v[1] = w; ra.n = 42;
  rb = ra;
  ra.v[1].p.x = 9.0f;
  put((unsigned)(rb.w * 8.0)); putchar(' '); put((unsigned)(rb.v[1].p.x * 2.0f)); putchar(' ');
  put((unsigned)rb.n); putchar('\n');
  return 0;
}
