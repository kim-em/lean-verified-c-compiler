/* Outside the first slice (original work, Apache-2.0). The member form
   of range-read.c: [0 ... 1].x = i stores i into p[0].x and p[1].x, each
   store reading i, and the store of ++i into p[0].y, between them in
   layout order, may come between the reads in the semantics, where GCC
   reads i once.
   expect: slice.range */
struct P { int x, y; };
int f(void) {
  int i = 0;
  struct P p[2] = {[0 ... 1].x = i, [0].y = ++i};
  return 1 / (p[0].x == p[1].x);
}
int main(void) { return f() - 1; }
