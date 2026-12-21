/* Refused (original work, Apache-2.0); issue #1121. `(void *)(void *)0`
   is a null pointer but no null pointer constant (C17 6.3.2.3p3), so the
   inner conditional has type `void *` (6.5.15p6), GCC's `+ 1` adds one
   byte (GNU arithmetic on `void *`), the comparison is false and `p` is
   a null pointer. The pinned frontend takes it for a null pointer
   constant, types the conditional `int *`, and folds the condition to 1,
   which leaves `1 ? a : 0` and nothing for the slice to refuse. The
   driver refuses a pointer static initialiser with a `?`, a token that
   may form a pointer and one that may spell a pointer to `void`
   (Driver/BoolInit.lean, floatCondPtrs) until pin bump 4 (#1168). main returns 0 under GCC and 1 as the frontend folds it.
   The control is tests/intake/accept/null-const-forms.c (`1 ? a : 0`,
   no `void` spelling: admitted).
   expect: driver.null-cond-float */
int a[4];
static int *p = ((1 ? a : (void *)(void *)0) + 1 == a + 1) ? a : 0;
int main(void) { return p != 0; }
