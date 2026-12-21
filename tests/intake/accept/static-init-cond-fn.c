/* In the slice since fn-ptr F3b-i (original work, Apache-2.0); issue
   #862. The pointer-valued condition of a static initialiser's `?:` that
   the frontend folds is kept in the typed initialiser
   (lean-c-frontend#367), so the intake checks it: `&f`, a pointer to a
   function, which F3a refused there, is in the slice since F3b-i, as is
   the selected arm, &x. An arithmetic condition, as `!&f`, is still
   replaced by its value. */
static int f(int x) { return x; }
static int x;
static int *p = &f ? &x : 0;
int main(void) { return p != &x; }
