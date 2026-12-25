/* Outside the slice (original work, Apache-2.0): a volatile parameter of a definition whose
   structure result is returned in memory (Quake Q5 PR 4, #1397 item 8).
   expect: slice.volatile */
struct S { long a, b, c; };
struct S f(volatile long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }
