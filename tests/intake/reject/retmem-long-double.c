/* Outside the slice (original work, Apache-2.0): a structure result returned in memory with a
   long double member (Slice.copyTyOk; Quake Q5 PR 4).
   expect: slice.type */
struct S { long a; long double d; };
struct S f(long x) { struct S s; s.a = x; s.d = 1; return s; }
