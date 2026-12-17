/* Outside the slice (original work, Apache-2.0; decision 72): a call
   through a cast to a pointer to a function taking a block-scope
   structure, which the semantics, borrowing one unit's type identities
   for the external definition, makes undefined where another unit's
   definition may be compatible with both (docs/C-SEMANTICS.md, Known
   imprecisions, the home of an external definition).
   expect: slice.conv */
struct S { int a; };
void f(struct S *);
void g(void *p) { struct S { int a; }; ((void (*)(struct S *))f)(p); }
