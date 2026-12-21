/* Outside the slice: a union with a volatile member, whose other member
   is stored through a saved pointer (original work, Apache-2.0). The C
   semantics judges an access by the bytes when it no longer has the
   lvalue's designation, as for the saved `p` here (it keeps it for
   `*(&u.i)`, C17 6.5.3.2p4), and would find them volatile, though C17
   defines the store; the slice refuses the volatile members of the
   structures and unions it checks (Slice.memberOk). The fixture requires
   the member-selection refusal inside `&u.i` (`slice.member`; taking
   the address reads and writes nothing, C17 6.5.3.2p3, and `&u.i` is
   also refused as a union member's address, `slice.union-addr`, with or
   without the `volatile`); the store `*p = 1` is the modelled access.
   So no accepted program reaches it.
   expect: slice.member */
union uv { volatile int v; int i; };
int f(void) { union uv u = {0}; int *p = &u.i; *p = 1; return 0; }
