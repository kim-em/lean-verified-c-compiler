/* Outside the slice (original work, Apache-2.0): a pointer to a union's
   member converted, through void *, back to a pointer to the union. C17
   6.7.2.1p16 makes it point to the union, so the member access designates
   g.c, but the semantics classifies it by syntax as a possible
   representation access and would report a spurious unsequenced conflict
   with the store to g.i: refused until subobject provenance (ledger
   decision 52). Since #599 C2 the member access itself is past slice.pun
   (Slice.memberPun), and the address of the union's member is refused
   (slice.union-addr; lifted by #1067).
   expect: slice.union-addr */
union u { unsigned i; unsigned char c; };
union u g;
int f(void) { return ((g.i = 2) != 0) + ((union u *)(void *)&g.i)->c; }
