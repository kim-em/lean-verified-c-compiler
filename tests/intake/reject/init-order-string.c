/* Outside the first slice (original work, Apache-2.0). C17 6.7.9p19
   initialises s.b, whose value's comma writes s.s[0] = 'z', before s.s
   from "ab", which overwrites the 'z': f returns 'a'. lean-c-frontend
   gives the string step without a position, in layout order (s.s before
   s.b), which would write "ab" first and leave the comma's 'z'. A value
   that names the object being initialised, with a zero or string step,
   is refused until the frontend gives the list order
   (lean-c-frontend#166). The string step itself is in the slice; only
   the order is refused.
   expect: slice.init-order */
struct S { char s[4]; int b; };
int f(void) {
  struct S s = {.b = (s.s[0] = 'z', 1), .s = "ab"};
  return s.s[0];
}
int main(void) { return f() - 'a'; }
