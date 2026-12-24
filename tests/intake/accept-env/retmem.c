/* Foreign component of accept/retmem.c (original work, Apache-2.0): calls
   the unit's definitions whose structure results are returned in memory
   and checks every field of each result, one letter per check (y or n). */
int putchar(int c);
struct S { long a, b, c; };
typedef float vec3_t[3];
typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } plane_t;
typedef struct { unsigned allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; plane_t plane; void *ent; } trace_t;
struct S make(long x, long y);
trace_t trace(int k, float f, void *ent);
struct S pick(long x);
struct S six(long a, long b, long c, long d, long e, long f);
struct S mix(long a0, long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9,
             long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18,
             long a19, long a20, double d0, double d1, double d2, double d3, double d4, double d5,
             double d6, double d7);
struct S before(void);
struct S after(void);

static int bad;
static void check(int ok) { putchar(ok ? 'y' : 'n'); bad += !ok; }
static void s3(struct S s, long a, long b, long c) { check(s.a == a); check(s.b == b); check(s.c == c); }

int main(void) {
  int live = 0;
  s3(make(7, 4), 7, 8, 3);
  trace_t t = trace(3, 0.25f, &live);
  check(t.allsolid == 3); check(t.startsolid == 4); check(t.inopen == 5); check(t.inwater == 6);
  check(t.fraction == 0.25f);
  check(t.endpos[0] == 0.5f); check(t.endpos[1] == 0.75f); check(t.endpos[2] == 1.0f);
  check(t.plane.normal[0] == 5.0f); check(t.plane.normal[1] == 6.0f); check(t.plane.normal[2] == 7.0f);
  check(t.plane.dist == 8.0f); check(t.plane.type == 9); check(t.plane.signbits == 10);
  check(t.plane.pad[0] == 11); check(t.plane.pad[1] == 12);
  check(t.ent == &live);
  putchar(' ');
  s3(pick(5), 5, 6, 7);
  pick(0);
  check(1);
  putchar(' ');
  s3(six(1, 2, 3, 4, 5, 6), 5, 6, 4321);
  s3(mix(1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
         1, 2, 3, 4, 5, 6, 7, 8),
     5 + 600 + 210000, 1 + 2 + 3 + 4 + 7 + 8 + 9 + 10 + 11 + 12 + 13 + 14 + 15 + 16 + 17 + 18 + 19 + 20, 87654321);
  putchar(' ');
  s3(before(), 41, 42, 43);
  s3(after(), 51, 52, 53);
  putchar('\n');
  return bad;
}
