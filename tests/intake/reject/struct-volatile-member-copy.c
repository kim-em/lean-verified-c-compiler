/* Outside the slice: the copy of a structure with a volatile member
   (original work, Apache-2.0). An assignment or initialisation by a
   whole structure copies its bytes, the volatile ones included; the
   slice keeps every volatile member out (Slice.memberOk), so the
   target's ordinary copy never reaches a volatile byte.
   expect: slice.type */
struct s { volatile int v; int x; };
int f(void) { struct s a = { 1, 2 }; struct s b = a; b = a; return b.x; }
