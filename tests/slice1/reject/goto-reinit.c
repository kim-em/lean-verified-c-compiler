/* Outside the first slice (original work, Apache-2.0): a goto back over
   the initialisation of the structure s, inside s's block, so the
   initialiser runs again on the same object and reads its value from
   the first pass: gcc's program exits with 42. The semantics and the
   lowering zero an object of a structure type before its initialiser,
   so lean-cc's program would exit with 1; the slice refuses a jump back
   over the initialisation of a structure, union or array whose block
   the jump stays in (PR 76's first review).
   expect: slice1.goto-reinit */
struct S { int x; };
int main(void) {
  int again = 0;
  {
  L:;
    struct S s = { again ? s.x + 1 : 41 };
    if (!again) { again = 1; goto L; }
    return s.x;
  }
}
