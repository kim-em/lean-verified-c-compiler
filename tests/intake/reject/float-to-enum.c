/* Outside the slice: a floating value cast to an enumerated type (the
   semantics converts it through the compatible integer type,
   docs/C-SEMANTICS.md, *Conversions*, *Enumerated types (`intKindIn`)*; the
   intake refuses enumerated types) (original work, Apache-2.0).
   expect: slice.type */
enum e { A, B };
int f(void) { return (enum e)2.5 == B; }
