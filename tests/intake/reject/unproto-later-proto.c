/* Outside the slice (original work, Apache-2.0): a call with no
   argument through `int f();` of a function the unit only declares,
   whose later prototype `int f(void)` gives the merged type one (C17
   6.2.7p4); C17 defines the call (6.5.2.2p6, p9), and the slice refuses
   it, as knr-later-proto.c's call of a definition: a completeness limit.
   expect: slice.call */
int f(); int g(void) { return f(); } int f(void);
