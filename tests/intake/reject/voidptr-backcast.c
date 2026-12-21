/* Outside the slice (original work, Apache-2.0): a pointer to a union's
   member converted, through void *, back to a pointer to the union. C17
   6.7.2.1p16 makes it point to the union, so the member access designates
   g.c, but the semantics classifies it by syntax as a possible
   representation access and would report a spurious unsequenced conflict
   with the store to g.i: refused until subobject provenance (ledger
   decision 52), at the member access (slice.pun; since #361's P2 the
   conversion alone is not refused).
   expect: slice.pun */
union u { unsigned i; unsigned char c; };
union u g;
int f(void) { return ((g.i = 2) != 0) + ((union u *)(void *)&g.i)->c; }
