/* Refused (original work, Apache-2.0); issue #1121. As in
   null-cond-ptr-cmp.c, GCC's `+ 4` on the `void *` conditional adds four
   bytes, so `p` is `a + 1`; the pinned frontend adds four `int`s, and
   rebuilds the address sum from its base `a`, which leaves `(char *)a +
   16` and nothing for the slice to refuse. Refused by the driver
   (Driver/BoolInit.lean, floatCondPtrs) until pin bump 4 (#1168). main
   returns 1 under GCC and 4 as the frontend folds it.
   The control is tests/intake/accept/null-const-forms.c (`1 ? a : 0`,
   no `void` spelling: admitted).
   expect: driver.null-cond-float */
int a[8];
static int *p = (int *)((long)a + ((char *)((1 ? a : (void *)(void *)0) + 4) - (char *)a));
int main(void) { return (int)(p - a); }
