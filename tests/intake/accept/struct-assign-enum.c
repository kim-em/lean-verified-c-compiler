/* In the slice "structures and unions": assignment of structures with
   enumerated members (docs/design/ENUMS.md, E4), each of a complete
   enumeration wider than a byte, copied as its compatible type's bytes
   (C17 6.7.2.2p4). A Quake-shaped trace_t, with four qboolean members, a
   float, a float array, a nested plane structure and a pointer, assigned
   between globals, locals and through pointers, its four qboolean
   members holding distinct values of the compatible type (C17
   6.7.2.2p4: values other than the constants); an array of an
   enumeration and a nested structure holding one; and a signed
   enumeration with a negative constant, whose bytes survive the copy
   (original work, Apache-2.0). */
int putchar(int c);

typedef enum { qfalse, qtrue } qboolean;
typedef float vec3_t[3];
typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } cplane_t;
typedef struct {
  qboolean allsolid, startsolid, inopen, inwater;
  float fraction;
  vec3_t endpos;
  cplane_t plane;
  void *ent;
} trace_t;

enum colour { RED = 1, GREEN = 2, BLUE = 4 };
enum sign { NEG = -5, ZERO = 0, POS = 5 };
struct palette { enum colour c[3]; int n; };
struct outer { struct palette p; enum sign s; long tag; };

static trace_t gtrace, gsaved;
static struct outer go = { { { RED, GREEN, BLUE }, 3 }, NEG, 9L };

static void put(unsigned v) {
  char d[12];
  int n = 0;
  do { d[n++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (n) putchar(d[--n]);
}

static void show(const trace_t *t) {
  put((unsigned)t->allsolid); put((unsigned)t->startsolid); put((unsigned)t->inopen); put((unsigned)t->inwater);
  putchar(' ');
  put((unsigned)(int)(t->fraction * 4.0f)); putchar(' ');
  put((unsigned)(int)t->endpos[2]); putchar(' ');
  put((unsigned)t->plane.type); putchar(' ');
  putchar(t->ent ? 'e' : '0');
  putchar('\n');
}

static void copy(trace_t *dst, const trace_t *src) { *dst = *src; }

int main(void) {
  trace_t t, u;
  struct outer o;
  int x = 0;
  gtrace.allsolid = qfalse; gtrace.startsolid = qtrue; gtrace.inopen = qtrue; gtrace.inwater = qfalse;
  gtrace.fraction = 0.75f;
  gtrace.endpos[0] = 1.0f; gtrace.endpos[1] = 2.0f; gtrace.endpos[2] = 7.0f;
  gtrace.plane.type = 3;
  gtrace.ent = &x;
  t = gtrace;
  show(&t);
  copy(&u, &t);
  show(&u);
  t.allsolid = (qboolean)7; t.startsolid = (qboolean)2; t.inopen = (qboolean)5; t.inwater = (qboolean)9;
  copy(&u, &t);
  show(&u);
  u.allsolid = qtrue;
  gsaved = u;
  show(&gsaved);
  show(&gtrace);
  o = go;
  go.p.c[1] = RED;
  put((unsigned)o.p.c[0]); put((unsigned)o.p.c[1]); put((unsigned)o.p.c[2]); putchar(' ');
  putchar(o.s == NEG ? '-' : '+'); put((unsigned)(-(int)o.s)); putchar(' ');
  put((unsigned)o.tag); putchar('\n');
  return 0;
}
