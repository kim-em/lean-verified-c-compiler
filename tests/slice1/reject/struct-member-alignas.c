/* Outside the slice: an alignment specifier on a member, even of the
   member type's own alignment; C17 6.2.7p1 compares member alignment
   specifiers across units (original work, Apache-2.0).
   expect: slice1.member-align */
struct s { _Alignas(4) int x; };
struct s g;
int f(void) { return g.x; }
