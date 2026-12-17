/* Outside the first slice (original work, Apache-2.0). C17 6.7.9p19
   initialises s.s from "ab" before s.b; the comma expression computing
   s.b's value, which writes s.s[0] = 'z', is indeterminately sequenced
   with that initialisation (p23), so f may return 'z' or 'a'.
   lean-c-frontend gives the string step without a position, in layout
   order (after s.b), so the semantics would always evaluate the comma
   before the string write and return 'a', and cannot tell this list from
   one whose string comes after s.b in the list. A value with a side
   effect that names the object being initialised, with a zero or string
   step, is refused until the frontend gives the list order
   (lean-c-frontend#166). (String initialisers are outside the slice too,
   slice.init.)
   expect: slice.init-order */
struct S { int b; char s[4]; };
int f(void) {
  struct S s = {.s = "ab", .b = (s.s[0] = 'z', 1)};
  return s.s[0];
}
int main(void) { return f() - 'z'; }
