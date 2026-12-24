/* Outside the slice (original work, Apache-2.0): a call in the unit of a function whose
   structure result is returned in memory, until PR C2 (Quake Q5 PR 4).
   expect: slice.type */
struct S { long a, b, c; };
struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }
long use(long x) { struct S t; t = f(x); return t.a; }
