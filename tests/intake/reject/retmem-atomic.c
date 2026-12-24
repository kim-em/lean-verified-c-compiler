/* Outside the slice (original work, Apache-2.0): an atomic structure result (#1396; Quake Q5 PR 4).
   expect: profile.atomics (frontend) */
struct S { long a, b, c; };
_Atomic struct S f(long x) { struct S s; s.a = x; s.b = x; s.c = x; return s; }
