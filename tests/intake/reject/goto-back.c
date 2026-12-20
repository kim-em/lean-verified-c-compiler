/* Outside the first slice (original work, Apache-2.0): a goto back
   across the declaration of x, which has no initialiser, inside x's
   block. C17 6.8p3 makes x indeterminate again when the declaration is
   reached again (docs/C-SEMANTICS.md, *A declaration reached again*),
   and the slice refuses a jump back that reaches such a declaration
   again.
   expect: slice.goto-back */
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
