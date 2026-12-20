/* Outside the slice (original work, Apache-2.0); issue #862. The
   condition of a static initialiser's `?:` that the frontend folds is
   kept in the typed initialiser (lean-c-frontend#367), so the intake
   checks it: `&f`, a pointer to a function, is refused there as anywhere
   (the selected arm, &x, is in the slice).
   expect: slice.type */
static int f(int x) { return x; }
static int x;
static int *p = &f ? &x : 0;
int main(void) { return p != &x; }
