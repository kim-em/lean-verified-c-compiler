/* Outside the slice: the assignment of a structure with a volatile
   member (original work, Apache-2.0). C17 6.5.16.1p2 transfers the
   member values (padding may take unspecified values, 6.2.6.1p6); the
   lowering emits it as a byte copy (`copy`) over the structure's
   layout, which would touch the volatile member's bytes. The slice
   keeps every volatile member out (Slice.memberOk), so the target's
   ordinary copy never reaches a volatile byte. Without the `volatile`
   the unit is in the slice.
   expect: slice.type */
struct s { volatile int v; int x; };
int f(void) { struct s a = { 1, 2 }; struct s b = { 0, 0 }; b = a; return b.x; }
