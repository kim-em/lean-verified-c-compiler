/* Outside the slice (original work, Apache-2.0; decision 72): a call
   through a cast to a pointer to a function taking a block-scope
   structure, which the semantics, borrowing one unit's type identities
   for the external definition, makes undefined where another unit's
   definition may be compatible with both (docs/C-SEMANTICS.md, Known
   imprecisions, the home of an external definition). Since fn-ptr F3a
   the intake refuses the call through the pointer, and the cast, by the
   pointer's type: its parameter holds a pointer to a structure, outside
   the slice until fn-ptr F3b-ii, which must keep this call out (its
   decision-72 refusal, slice.fnptr-twin).
   expect: slice.type */
struct S { int a; };
void f(struct S *);
void g(void) { struct S { int a; } t = {0}; ((void (*)(struct S *))f)(&t); }
