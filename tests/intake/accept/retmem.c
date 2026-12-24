/* In the slice since Quake Q5 PR 4: definitions whose structure result is
   returned in memory (psABI §3.2.3, class MEMORY: over 16 bytes), entered
   only by calls in from the environment (accept-env/retmem.c), with the
   only return the slice admits there, `return x;` of a local, and the end
   of the body reached with no return (original work, Apache-2.0). */
struct S { long a, b, c; };
typedef float vec3_t[3];
typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } plane_t;
typedef struct { unsigned allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; plane_t plane; void *ent; } trace_t;

static long twice(long x) { return 2 * x; }

struct S make(long x, long y) {
  struct S s;
  s.a = x;
  s.b = twice(y);
  s.c = x - y;
  return s;
}

trace_t trace(int k, float f) {
  trace_t t;
  t.allsolid = k;
  t.startsolid = k + 1;
  t.inopen = 0;
  t.inwater = 1;
  t.fraction = f;
  t.endpos[0] = f;
  t.endpos[1] = 2.0f * f;
  t.endpos[2] = 0.5f;
  t.plane.normal[0] = 0.0f;
  t.plane.normal[1] = 0.0f;
  t.plane.normal[2] = 1.0f;
  t.plane.dist = 3.0f;
  t.plane.type = 2;
  t.plane.signbits = 0;
  t.plane.pad[0] = 0;
  t.plane.pad[1] = 0;
  t.ent = 0;
  return t;
}

struct S pick(long x) {
  if (x > 0) {
    struct S s;
    s.a = x;
    s.b = x;
    s.c = x;
    return s;
  }
}
