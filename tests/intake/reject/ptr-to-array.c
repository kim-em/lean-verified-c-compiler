/* Outside the slice (original work, Apache-2.0; decision 72): a
   pointer to an array, whose decay fails to commit an ambiguous pointer
   in the semantics, as an access would (docs/C-SEMANTICS.md, Known
   imprecisions).
   expect: slice.type */
int a[2];
int f(void) { int (*p)[2] = &a; return *(*p + 1); }
