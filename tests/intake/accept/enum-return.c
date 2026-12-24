/* In the slice since docs/design/ENUMS.md E3-ii (formerly
   tests/intake/reject/enum-return.c): calls of an external function whose
   result has an enumerated type, read as its compatible integer type
   (OfAbi.enum), one whose value is discarded and one whose value is
   compared (original work, Apache-2.0). The function and main are in its
   foreign component, accept-env/enum-return.c. */
enum e { A, B };
enum e get(void);
int f(void) { get(); return get() == B ? 4 : 2; }
