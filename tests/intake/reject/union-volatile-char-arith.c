/* Outside the slice: a round trip through a character pointer with
   arithmetic that nets to zero, `(int *)((unsigned char *)&u.i + 1 - 1)`,
   on a union with a volatile member (original work, Apache-2.0). The
   semantics judges such an access by the bytes, stricter than C17
   6.3.2.3p7 (docs/C-SEMANTICS.md; char_trip_arith_bytes), so the intake
   refuses the member.
   expect: slice.member */
union uv { volatile int v; int i; };
int f(void) {
  union uv u;
  u.i = 1;
  return *(int *)((unsigned char *)&u.i + 1 - 1);
}
