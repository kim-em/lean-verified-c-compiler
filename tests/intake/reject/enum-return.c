/* Outside the slice: a call of an external function whose result has an
   enumerated type. The semantics reads such a result as its compatible
   integer type (OfAbi.enum), but the slice has no enumerated types, so
   the call (whose value is discarded) is refused for its type (original
   work, Apache-2.0).
   expect: slice.type */
enum e { A, B };
enum e get(void);
int f(void) { get(); return 0; }
