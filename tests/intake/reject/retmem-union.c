/* Outside the slice (original work, Apache-2.0): a union result returned in memory (Quake Q5 PR 4).
   expect: slice.type */
union U { long a[3]; double d; };
union U f(long x) { union U u; u.a[0] = x; u.a[1] = x; u.a[2] = x; return u; }
