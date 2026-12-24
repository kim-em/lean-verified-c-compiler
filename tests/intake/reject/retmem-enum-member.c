/* Outside the slice (original work, Apache-2.0): a structure result returned in memory with an
   enumerated member (Slice.copyTyOk; Enums E4 will lift it; Quake Q5 PR 4).
   expect: slice.type */
typedef enum { qfalse, qtrue } qboolean;
struct S { long a, b; qboolean c; };
struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = qtrue; return s; }
