/* In the slice: the scalar counterpart of tests/intake/reject/goto-reinit.c
   (original work, Apache-2.0). A goto back over the initialisation of the
   int x, inside x's block, runs the initialiser again on the same object
   (C17 6.8p3: an initialiser is evaluated each time its declaration is
   reached), which reads x's value from the first pass: a scalar's
   initialiser is one store of a value computed first, so lean-cc's
   program exits with 42, as gcc's does (issue #78; docs/C-SEMANTICS.md,
   *A declaration reached again*). */
int main(void) {
  int again = 0;
  {
  L:;
    int x = again ? x + 1 : 41;
    if (!again) { again = 1; goto L; }
    return x;
  }
}
