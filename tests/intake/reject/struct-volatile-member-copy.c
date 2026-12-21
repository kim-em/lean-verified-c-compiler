/* Outside the slice: the assignment of a structure with a volatile
   member (original work, Apache-2.0). C17 6.5.16.1p2 transfers the
   member values (padding may take unspecified values, 6.2.6.1p6); for
   a structure the slice admits, the lowering emits it as an ordinary
   byte copy (`copy`, gated on `copyOk`), which here would touch the
   volatile member's bytes. Two guards refuse it, at the assignment, its
   only refusal: the slice's assignment check (`checkAggAssign`, through
   `Slice.memberOk`) and the copy's own member check (`copyOk`,
   `copyTyOk`, which tests each member's `volatile`), so the IR's
   ordinary copy never reaches a volatile byte. Without the
   `volatile` the unit is in the slice.
   expect: slice.type */
struct s { volatile int v; int x; };
void f(struct s *a, struct s *b) { *b = *a; }
