/* Outside the slice until docs/design/ENUMS.md E3-ii: a parameter of
   enumerated type (`Slice.enumSigReject`), converted here to a floating
   type, which is in the slice since E3-i (tests/intake/accept/enums-objects.c)
   (original work, Apache-2.0).
   expect: slice.type */
enum e { A, B };
double f(enum e x) { return x; }
