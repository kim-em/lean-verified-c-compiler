/* In the slice since fn-ptr F3b-i (original work, Apache-2.0): `&f` in
   a static initialiser's condition (F3a refused it, `slice.expr`,
   walking the retained typed initialiser). The frontend folds the
   condition and keeps `f` (#862), and since F3b-i admits `&f`, the
   retained condition passes the slice check too. */
typedef int (*F)(int);
static int f(int x) { return x; }
static F p = &f ? f : 0;
int main(void) { return p(0); }
