/* Foreign component of accept/retmem-enum.c (original work, Apache-2.0):
   calls the unit's definitions whose structure results, with enumerated
   members, are returned in memory, and checks every field of each result,
   one letter per check (y or n). */
int putchar(int c);
typedef enum { qfalse, qtrue } qboolean;
enum colour { red = 2, green = 5, blue = 9 };
struct S { long a, b; qboolean c; };
typedef float vec3_t[3];
typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } plane_t;
typedef struct { qboolean allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; plane_t plane; void *ent; } trace_t;
struct C { enum colour c[3]; long n; enum colour last; };
struct S f(long x);
trace_t trace(int k, float f, void *ent);
struct C colours(long n);

static int bad;
static void check(int ok) { putchar(ok ? 'y' : 'n'); bad += !ok; }

int main(void) {
  int live = 0;
  struct S s = f(40);
  check(s.a == 40); check(s.b == 41); check(s.c == qtrue);
  putchar(' ');
  trace_t t = trace(3, 0.25f, &live);
  check(t.allsolid == 7); check(t.startsolid == qfalse); check(t.inopen == 3); check(t.inwater == qtrue);
  check(t.fraction == 0.25f);
  check(t.endpos[0] == 0.5f); check(t.endpos[1] == 0.75f); check(t.endpos[2] == 1.0f);
  check(t.plane.normal[0] == 5.0f); check(t.plane.normal[1] == 6.0f); check(t.plane.normal[2] == 7.0f);
  check(t.plane.dist == 8.0f); check(t.plane.type == 9); check(t.plane.signbits == 10);
  check(t.plane.pad[0] == 11); check(t.plane.pad[1] == 12);
  check(t.ent == &live);
  putchar(' ');
  struct C c = colours(-6);
  check(c.c[0] == red); check(c.c[1] == green); check(c.c[2] == blue); check(c.n == -6); check(c.last == green);
  putchar('\n');
  return bad;
}
