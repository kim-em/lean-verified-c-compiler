/* Outside the slice (original work, Apache-2.0): a definition without a prototype whose
   structure result is returned in memory (Slice.retMemDefOk; Quake Q5 PR 4).
   expect: slice.type */
struct S { long a, b, c; };
struct S f(x) long x; { struct S s; s.a = x; s.b = x; s.c = x; return s; }
