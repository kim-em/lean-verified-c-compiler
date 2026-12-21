/* Refused (original work, Apache-2.0); issue #1121. `(void *)(void *)0`
   is a null pointer but no null pointer constant (C17 6.3.2.3p3), so the
   conditional has type `void *` (6.5.15p6) and GCC's `+ 1` adds one
   byte (GNU arithmetic on `void *`). The pinned frontend takes it for a
   null pointer constant, types the conditional `int *`, and folds the
   floating initialiser to a constant, leaving nothing for the slice to
   refuse. The driver refuses a floating static initialiser with a `?`
   and a token that may form a pointer (Driver/BoolInit.lean,
   floatCondPtrs) until the frontend's fix. A floating member of a structure: main returns 1 under GCC and 4 as the frontend folds it. The control is
   tests/intake/driver-accept/null-cond-float-ok.c.
   expect: driver.null-cond-float */
int a[4];
static struct { int k; double x; } d = { 0, (char *)((1 ? a : (void *)(void *)0) + 1) - (char *)a };
int main(void) { return (int)d.x; }
