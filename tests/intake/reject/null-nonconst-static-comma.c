/* Outside the slice (original work, Apache-2.0); issue #1121. A comma
   between the pointer arithmetic and the conditional of
   tests/intake/driver-reject/null-nonconst-static-add.c, which GCC folds as an
   extension (main returning 1): the frontend refuses it, a comma
   expression being no constant expression (C17 6.6p3), so the slice's
   refusal of pointer arithmetic on a conditional (Slice.condBase) need
   not look through it.
   expect: init.not-constant (frontend) */
int a[4];
static char *r = (char *)((0, (1 ? a : (void *)(void *)0)) + 1);
int main(void) { return (int)(r - (char *)a); }
