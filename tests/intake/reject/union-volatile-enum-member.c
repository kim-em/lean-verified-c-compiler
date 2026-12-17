/* Outside the slice: a union with a volatile member of an enumerated
   type beside a wider member (original work, Apache-2.0). The C
   semantics, which sizes no enumerated type, gives such a member every
   byte of the union as volatile, so an access of a byte past the
   enumerated object by the bytes, `((unsigned char *)&u)[12]`, is
   undefined there, stricter than C17 (docs/C-SEMANTICS.md); the slice
   keeps volatile and enumerated members out (Slice.memberOk), so no
   accepted program reaches those bytes.
   expect: slice.type */
enum e { A };
union u { volatile enum e x; unsigned char bytes[16]; };
int f(void) { union u l = {0}; l.bytes[12] = 0; return l.bytes[12]; }
