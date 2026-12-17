/* Outside the first slice (original work, Apache-2.0). An explicit empty
   initialiser (GNU, C23) for s.a comes last in the list, so C17 6.7.9p19
   zeroes s.a after the value of s.b, whose comma writes s.a.x = 9, is
   evaluated: f returns 0. lean-c-frontend gives a zero step without a
   position, in layout order (s.a first), which would give 9. A value
   with a side effect that names the object being initialised, with a
   zero or string step, is refused until the frontend gives the list
   order (lean-c-frontend#166).
   expect: slice.init-order */
struct A { int x; };
struct S { struct A a; int b; };
int f(void) {
  struct S s = {.b = (s.a.x = 9, 2), .a = {}};
  return s.a.x;
}
int main(void) { return f(); }
