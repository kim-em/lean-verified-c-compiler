/* Outside the slice: a union with a volatile member, whose other member
   is written by name (original work, Apache-2.0). C17 defines `u.i = 1`
   here (6.5.2.3p3: the lvalue has the member's own, non-volatile type),
   but its bytes are the volatile member's, to which the IR (Lc and
   Cfg's block semantics) forbids an ordinary access (IR.NoVolHit); the
   slice refuses the volatile members of the structures and unions it
   checks (Slice.memberOk), here at the member access (`slice.member`,
   its only one), so no accepted program reaches it (#959). The read is union-volatile-member-read.c.
   Without the `volatile` the unit is in the slice.
   expect: slice.member */
union uv { volatile int v; int i; };
void f(void) { union uv u = {0}; u.i = 1; }
