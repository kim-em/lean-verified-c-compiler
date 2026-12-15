/* Outside the first slice (original work, Apache-2.0): a goto back
   across the declaration of x, which has no initialiser, inside x's
   block. C17 6.8p3 makes x indeterminate again when the declaration is
   reached again, but the frontend's program has no statement there and
   would keep x's value (docs/C-SEMANTICS.md, *A declaration reached
   again*), so the slice refuses a jump back inside a block with such an
   object.
   expect: slice1.goto-back */
int f(void) {
  int i = 0;
  {
  again:;
    int x;
    if (i) return x;
    x = 7;
    i = 1;
    goto again;
  }
}
int main(void) { return f(); }
