/* Outside the first slice (original work, Apache-2.0). The member form
   of range-read.c: [0 ... 1].x = i stores i into p[0].x and p[1].x, each
   store reading i, and the evaluation of ++i for p[0].y, whose store
   follows both .x stores, may come between the reads in the semantics
   (C17 6.7.9p23). GCC 11.5 at -O0 -fPIE reads i before ++i, stores that
   one value into p[0].x and p[1].x, and reads i again after ++i only
   for p[0].y's value (at -O1 and -O2 it folds f to return 1).
   expect: slice.range */
struct P { int x, y; };
int f(void) {
  int i = 0;
  struct P p[2] = {[0 ... 1].x = i, [0].y = ++i};
  return 1 / (p[0].x == p[1].x);
}
int main(void) { return f() - 1; }
