/* Outside the slice: a compound literal, here of a structure with a
   bit-field member, whose zero step the semantics takes
   (`Red.litZeroBF`; docs/C-SEMANTICS.md, *Compound literals*; original
   work, Apache-2.0).
   expect: slice.expr */
struct s { int a : 3; int b; };
int f(void) { return ((struct s){.b = 1}).b; }
