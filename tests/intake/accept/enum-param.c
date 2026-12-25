/* In the slice since docs/design/ENUMS.md E3-ii (formerly
   tests/intake/reject/enum-param.c): a function the environment calls
   back with a parameter of enumerated type, bound at its compatible
   integer type (original work, Apache-2.0). Called from its foreign
   component, accept-env/enum-param.c. */
enum e { A, B, C = 9 };
int cb(enum e x) { return x == B ? 7 : x == C ? 5 : 3; }
