/* Outside the first slice (original work, Apache-2.0). C17 6.7.9p19
   initialises p.y (whose value is a call, which may have side effects)
   before p.x in list order; lean-c-frontend gives layout order (p.x
   first), so the designators put the list out of layout order with a call
   among the values: refused until the frontend gives the list order
   (lean-c-frontend#166).
   expect: slice.init-order */
struct P { int x, y; };
static int g(void) { return 2; }
int f(void) {
  struct P p = {.y = g(), .x = 1};
  return p.x + p.y;
}
int main(void) { return f() - 3; }
