/* Outside the first slice (original work, Apache-2.0). The designators
   put the list out of layout order, with calls among the values, which
   record their turn: in list order (C17 6.7.9p19; lean-c-frontend's steps
   since lean-c-frontend#166) g() is called first and f returns 3 (the
   program exits 0); gcc 11 -O0 evaluates in layout order, h() first, so f
   returns 0 (the program exits 253). 6.7.9p23 leaves the order of the
   evaluations open, and there the semantics is to follow GCC (decision
   43), so such a list is refused (docs/COMPLETENESS.md).
   expect: slice.init-order */
struct P { int x, y; };
static int n;
static int g(void) { return n++ == 0 ? 2 : 0; }
static int h(void) { return n++ == 1 ? 1 : 0; }
int f(void) {
  struct P p = {.y = g(), .x = h()};
  return p.x + p.y;
}
int main(void) { return f() - 3; }
