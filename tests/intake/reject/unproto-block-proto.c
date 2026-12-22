/* Outside the slice (original work, Apache-2.0): a call with no
   argument through a block-scope `extern int f();` of a function the
   unit only declares, whose prototype `extern int f(void);` in another
   function's block, out of the call's scope (C17 6.2.1p4), gives the
   frontend's merged entry one; with a compatible definition, as `int
   f(void)` in another unit, C17 defines the call (6.5.2.2p6, p9). The
   slice refuses it on the merged entry, a completeness limit
   (unproto-later-proto.c's case).
   expect: slice.call */
int h(void) { extern int f(void); return 1; }
int g(void) { extern int f(); return f(); }
