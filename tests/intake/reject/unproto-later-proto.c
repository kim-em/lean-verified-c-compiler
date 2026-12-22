/* Outside the slice (original work, Apache-2.0): a call with no
   argument through `int f();` of a function the unit only declares,
   whose later prototype `int f(void)` gives the frontend's merged entry
   one (at the later declaration, C17 6.2.7p4 gives the composite type;
   the call sees `int f()`). With a compatible definition, as `int
   f(void)` in another unit, C17 defines the call (6.5.2.2p6, p9); the
   slice refuses it, as knr-later-proto.c's call of a definition: a
   completeness limit.
   expect: slice.call */
int f(); int g(void) { return f(); } int f(void);
