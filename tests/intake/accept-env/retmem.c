/* Foreign component of accept/retmem.c (original work, Apache-2.0): calls
   the unit's definitions whose structure results are returned in memory. */
int putchar(int c);
struct S { long a, b, c; };
typedef float vec3_t[3];
typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } plane_t;
typedef struct { unsigned allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; plane_t plane; void *ent; } trace_t;
struct S make(long x, long y);
trace_t trace(int k, float f);
struct S pick(long x);

static void digit(long v) { putchar('0' + (int)(v % 10)); }

int main(void) {
  struct S s = make(7, 4);
  trace_t t = trace(3, 0.25f);
  struct S p = pick(5);
  digit(s.a); digit(s.b); digit(s.c);
  digit(t.allsolid); digit(t.startsolid); digit(t.inwater);
  digit((long)(t.fraction * 4.0f)); digit((long)(t.endpos[1] * 2.0f)); digit((long)t.plane.dist);
  digit(t.plane.type); digit(t.ent == 0);
  digit(p.a + p.b + p.c);
  putchar('\n');
  return (int)(s.a + s.b + s.c) - 18;
}
