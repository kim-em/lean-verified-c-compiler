/* Outside the slice (original work, Apache-2.0; decision 72): a call
   through a cast to a pointer to a function taking a block-scope
   structure, which the semantics, borrowing one unit's type identities
   for the external definition, makes undefined where another unit's
   definition may be compatible with both (docs/C-SEMANTICS.md, Known
   imprecisions, the home of an external definition). The block-scope
   `struct S` is a twin of the file-scope one (one tag), so the cast's
   type is refused (fn-ptr F3b-ii, Slice.checkTwins).
   expect: slice.fnptr-twin */
struct S { int a; };
void f(struct S *);
void g(void) { struct S { int a; } t = {0}; ((void (*)(struct S *))f)(&t); }
