/* Outside the slice: a union with a volatile member, whose other member
   is read by name (original work, Apache-2.0). C17 defines the read of
   `u.i` here (6.5.2.3p3), but its bytes are the volatile member's,
   to which the IR (Lc and Cfg's block semantics) forbids an ordinary
   access (IR.NoVolHit); the
   slice refuses the volatile members of the structures and unions it
   checks (Slice.memberOk), here at the member access (`slice.member`,
   its only one), so no accepted program reaches it (#959). The write is
   union-volatile-member-named.c. Without the `volatile` the unit is in
   the slice.
   expect: slice.member */
union uv { volatile int v; int i; };
int f(void) { union uv u = {0}; return u.i; }
