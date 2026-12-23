/* Outside the slice: an enumerated value converted to a floating type
   (the semantics converts it through the compatible integer type,
   docs/C-SEMANTICS.md, *Conversions*, *Enumerated types (`intKindIn`)*; the
   intake refuses enumerated types) (original work, Apache-2.0).
   expect: slice.type */
enum e { A, B };
double f(enum e x) { return x; }
