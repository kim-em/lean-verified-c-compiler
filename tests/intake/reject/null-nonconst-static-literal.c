/* Outside the slice (original work, Apache-2.0); issue #1121.
   `(void *)(void *)0` is a null pointer but no null pointer constant
   (C17 6.3.2.3p3), so the conditional has type `void *` (6.5.15p6) and
   GCC's arithmetic on it counts bytes (GNU arithmetic on `void *`). The
   pinned frontend folds a static initialiser's conditional of constant
   condition, the arm not selected replaced by a null pointer, so the
   slice's refusal of that operand (Slice.checkConv) never sees it, and
   keeps the type it gave the conditional, `int *`. The slice refuses
   pointer arithmetic on a conditional in a static initialiser
   (Slice.checkStaticInit, Slice.condBase). The form: a file-scope compound literal's initialiser (the compound literal's symbol is refused too, names.symbol).
   expect: slice.init */
int a[4];
static char **r = &(char *){ (char *)((1 ? a : (void *)(void *)0) + 1) };
int main(void) { return (int)(*r - (char *)a); }
