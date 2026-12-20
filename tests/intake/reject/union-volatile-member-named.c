/* Outside the slice: a union with a volatile member, whose other member
   is read and written by name (original work, Apache-2.0). C17 defines
   `u.i` here (6.5.2.3p3: the lvalue has the member's own, non-volatile
   type), but its bytes are the volatile member's, which the target
   forbids an ordinary access to (IR.NoVolHit); the slice refuses the
   volatile members of the structures and unions it checks
   (Slice.memberOk), here at each member access (`slice.member`), so no
   accepted program reaches it (#959). Without the `volatile` the unit
   is in the slice.
   expect: slice.member */
union uv { volatile int v; int i; };
int f(void) { union uv u = {0}; u.i = 1; return u.i; }
