/* In the slice since Quake Q5 PR 4: definitions whose structure result is
   returned in memory (psABI §3.2.3, class MEMORY; the slice's structures
   of over 16 bytes, C.retInMem), entered only by calls in from the
   environment (accept-env/retmem.c), with the only return the slice
   admits there, `return x;` of a local (also through _Generic), and the
   end of the body reached with no return. The result's address is the
   first INTEGER argument: six() moves its sixth declared one to the
   stack, mix() has 21 INTEGER and 8 SSE parameters. before() and after()
   are written with `()` and have a prototype from a compatible
   declaration (C17 6.2.7), before and after the definition (original
   work, Apache-2.0). */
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

trace_t trace(int k, float f, void *ent) {
  trace_t t;
  t.allsolid = k;
  t.startsolid = k + 1;
  t.inopen = k + 2;
  t.inwater = k + 3;
  t.fraction = f;
  t.endpos[0] = 2.0f * f;
  t.endpos[1] = 3.0f * f;
  t.endpos[2] = 4.0f * f;
  t.plane.normal[0] = 5.0f;
  t.plane.normal[1] = 6.0f;
  t.plane.normal[2] = 7.0f;
  t.plane.dist = 8.0f;
  t.plane.type = 9;
  t.plane.signbits = 10;
  t.plane.pad[0] = 11;
  t.plane.pad[1] = 12;
  t.ent = ent;
  return t;
}

struct S pick(long x) {
  if (x > 0) {
    struct S s;
    s.a = x;
    s.b = x + 1;
    s.c = x + 2;
    return s;
  }
}

struct S six(long a, long b, long c, long d, long e, long f) {
  struct S s;
  s.a = e;
  s.b = f;
  s.c = a + 10 * b + 100 * c + 1000 * d;
  return _Generic(a, long: s);
}

struct S mix(long a0, long a1, long a2, long a3, long a4, long a5, long a6, long a7, long a8, long a9,
             long a10, long a11, long a12, long a13, long a14, long a15, long a16, long a17, long a18,
             long a19, long a20, double d0, double d1, double d2, double d3, double d4, double d5,
             double d6, double d7) {
  struct S s;
  s.a = a4 + 100 * a5 + 10000 * a20;
  s.b = a0 + a1 + a2 + a3 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19;
  s.c = (long)(d0 + 10.0 * d1 + 100.0 * d2 + 1000.0 * d3 + 10000.0 * d4 + 100000.0 * d5 + 1000000.0 * d6 + 10000000.0 * d7);
  return s;
}

struct S before(void);
struct S before() {
  struct S s;
  s.a = 41;
  s.b = 42;
  s.c = 43;
  return s;
}

struct S after() {
  struct S s;
  s.a = 51;
  s.b = 52;
  s.c = 53;
  return s;
}
struct S after(void);
