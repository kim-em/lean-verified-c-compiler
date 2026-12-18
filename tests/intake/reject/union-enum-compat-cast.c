/* Outside the slice: a union with an ordinary member of an enumerated
   type beside a volatile member, read through a pointer to the
   enumerated type's compatible type (original work, Apache-2.0).
   `enum e` is compatible with `unsigned int` here (6.7.2.2p4), so
   `*(unsigned int *)&u.x` may read `u.x` (6.5p7). The C semantics keeps
   the two types apart and judges the access by its bytes, which `u.v`'s
   cover: undefined there, stricter than C17 (docs/C-SEMANTICS.md,
   enum_compat_cast_bytes). The slice keeps volatile and enumerated
   members out (Slice.memberOk), so no accepted program makes it.
   expect: slice.type */
enum e { A };
union u { enum e x; volatile long v; };
unsigned f(void) { union u l = {0}; return *(unsigned int *)&l.x; }
