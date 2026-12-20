/* Outside the first slice (original work, Apache-2.0).
   expect: slice.expr
   `&f` in a static initialiser's condition: the frontend folds the
   condition and keeps `f`, but the slice walks the retained typed
   initialiser and refuses `&f` until fn-ptr F3b (#862). */
typedef int (*F)(int);
static int f(int x) { return x; }
static F p = &f ? f : 0;
int main(void) { return p(0); }
