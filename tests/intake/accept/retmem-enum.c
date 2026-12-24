/* In the slice since Enums E4 (docs/design/ENUMS.md) with Quake Q5 PR 4:
   structure results returned in memory (C.retInMem, more than 16 bytes)
   with enumerated members of a kind of the slice (Slice.copyTyOk's .enum
   arm), Quake's trace_t with qboolean flags among them, entered by calls
   in from the environment (accept-env/retmem-enum.c), with distinct
   enumerator values in each flag (original work, Apache-2.0). */
typedef enum { qfalse, qtrue } qboolean;
enum colour { red = 2, green = 5, blue = 9 };
struct S { long a, b; qboolean c; };
typedef float vec3_t[3];
typedef struct { vec3_t normal; float dist; unsigned char type, signbits, pad[2]; } plane_t;
typedef struct { qboolean allsolid, startsolid, inopen, inwater; float fraction; vec3_t endpos; plane_t plane; void *ent; } trace_t;
struct C { enum colour c[3]; long n; enum colour last; };

struct S f(long x) {
  struct S s;
  s.a = x;
  s.b = x + 1;
  s.c = qtrue;
  return s;
}

trace_t trace(int k, float f, void *ent) {
  trace_t t;
  t.allsolid = (qboolean)7;
  t.startsolid = qfalse;
  t.inopen = (qboolean)k;
  t.inwater = qtrue;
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

struct C colours(long n) {
  struct C c;
  c.c[0] = red;
  c.c[1] = green;
  c.c[2] = blue;
  c.n = n;
  c.last = green;
  return c;
}
