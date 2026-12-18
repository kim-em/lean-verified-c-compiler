/* Outside the slice: a character access through a cast of a union's own
   address, beside a volatile member (original work, Apache-2.0).
   C17 6.7.2.1p16 lets `*(unsigned char *)&l` read `l.c`. The C
   semantics takes the character cast before it can pick the member, so
   it judges the access by the union's bytes, which `l.v`'s cover:
   undefined there, stricter than C17 (docs/C-SEMANTICS.md). The slice
   keeps volatile members out (Slice.memberOk), so no accepted program
   makes it.
   expect: slice.type */
union u { unsigned char c; volatile int v; };
int f(void) { union u l = { .c = 7 }; return *(unsigned char *)&l; }
