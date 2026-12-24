/* Outside the slice (original work, Apache-2.0): a structure result returned in memory with a
   flexible array member (Slice.copyTyOk; Quake Q5 PR 4).
   expect: slice.type */
struct S { long a, b, c; long d[]; };
struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }
