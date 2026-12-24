/* Outside the slice (original work, Apache-2.0): a structure result returned in memory with a
   volatile member (C17 defines returning it; C.Red.loadAgg has no rule for
   a volatile part, so it is refused, decision 72; Quake Q5 PR 4).
   expect: slice.type */
struct S { long a, b; volatile long c; };
struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }
