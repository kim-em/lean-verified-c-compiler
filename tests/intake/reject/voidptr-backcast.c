/* Outside the slice (original work, Apache-2.0): a pointer to a union's
   member converted, through void *, back to a pointer to the union. C17
   6.7.2.1p16 makes it point to the union, so the member access designates
   g.c, but the semantics classifies it by syntax as a possible
   representation access and would report a spurious unsequenced conflict
   with the store to g.i: refused until subobject provenance (ledger
   decision 52). Since #599 C2 the member access itself is past slice.pun
   (Slice.memberPun), and since UA2′ the address of the declared union's
   member is admitted (C.rootedLv; the access through the converted
   pointer is opaque on the shared bytes, C.touchKindAt), so the
   unsequenced store to g.i and the member access keep it out
   (slice.union-unseq).
   expect: slice.union-unseq */
union u { unsigned i; unsigned char c; };
union u g;
int f(void) { return ((g.i = 2) != 0) + ((union u *)(void *)&g.i)->c; }
