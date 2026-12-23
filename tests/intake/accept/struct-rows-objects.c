/* In the slice since the arrays-of-structures unblocker's PR 2 (original
   work, Apache-2.0): arrays of arrays of structures and unions as objects
   (C17 6.2.5p20, 6.5.2.1p3, 6.3.2.1p3), in the two patterns of
   WinQuake's r_aclip.c and r_draw.c. A static `fv_t fv[2][8]` whose rows
   are passed as pointers to their first structures and swapped by a
   ping-pong index; a difference of pointers to its structures; an
   automatic `mv_t verts[2][4]` without an initialiser, written by
   structure assignment and read; a row pointer to the static array; `*p`
   of a pointer to the whole array, `&*p` and `&p[0]`; a static
   initialiser of an array of arrays of structures, one with an address
   of a structure in another row; a member of such a
   type; a union case; and the arrays' sizes. Its output is fixed
   (struct-rows-objects.stdout, exit 0). */
int putchar(int c);

typedef struct { int v[3]; int flags; } fv_t;
typedef struct { int position[3]; } mv_t;
union U { int i; unsigned int u; };

static fv_t fv[2][8];
static fv_t init2[2][2] = {{{{1, 2, 3}, 4}, {{5, 6, 7}, 8}}, {{{9, 10, 11}, 12}}};
static union U uu[2][3];
static struct { fv_t m[2][2]; int n; } holder;
struct N { struct N *p; int k; };
static struct N na[2][3] = {[1][0] = {&na[0][2], 5}};

static void put_long(long v) {
  if (v < 0) { putchar('-'); v = -v; }
  if (v >= 10) put_long(v / 10);
  putchar('0' + (int)(v % 10));
}

static void out(long v) { put_long(v); putchar('\n'); }

static int clip(fv_t *in, fv_t *o, int n) {
  int i;
  for (i = 0; i < n; i++) { o[i] = in[i]; o[i].v[0] += 1; }
  return n;
}

static long diff(fv_t *p) { return p - &fv[0][0]; }

static long whole(fv_t (*p)[2][8]) {
  return (*p)[1][2].flags + (&*p == p) + (&p[0] == p) + ((*p)[1] - (*p)[0]);
}

int main(void) {
  mv_t verts[2][4];
  fv_t (*row)[8] = fv;
  int i, pp = 0;
  for (i = 0; i < 3; i++) { fv[0][i].v[0] = i; fv[0][i].flags = i * 2; }
  clip(fv[pp], fv[pp ^ 1], 3);
  pp ^= 1;
  out(fv[pp][0].v[0]);
  out(fv[pp][2].v[0]);
  out(fv[1][2].flags);
  out(diff(&fv[1][3]));
  out(row[1] - row[0]);
  for (i = 0; i < 4; i++) { verts[0][i].position[0] = i * 10; verts[0][i].position[1] = 0; verts[0][i].position[2] = 0; }
  verts[1][3] = verts[0][2];
  out(verts[1][3].position[0]);
  out(whole(&fv));
  out(init2[1][0].flags);
  out(init2[0][1].v[2]);
  out(init2[1][1].flags);
  holder.m[1][0] = init2[0][1];
  holder.n = 7;
  out(holder.m[1][0].v[0] + holder.n);
  uu[1][2].i = 9;
  out(uu[1][2].u);
  out((long)sizeof fv);
  out((long)sizeof fv[1]);
  out((long)sizeof verts);
  out(na[1][0].p == &na[0][2]);
  out(na[1][0].k + (na[0][2].p == 0));
  return 0;
}
