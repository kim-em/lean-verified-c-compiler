/* Outside the slice (original work, Apache-2.0; decision 72): a
   pointer to an array, whose decay fails to commit an ambiguous pointer
   in the semantics, as an access would (docs/C-SEMANTICS.md, Known
   imprecisions). This checks the general pointer-to-array type gate,
   by any slice.type diagnostic (the declaration, &a and the use each
   give one, so it does not pin any one of them), and the refusal path only: p = &a has a's
   provenance, with no ambiguity to commit.
   expect: slice.type */
int a[2];
int f(void) { int (*p)[2] = &a; return *(*p + 1); }
