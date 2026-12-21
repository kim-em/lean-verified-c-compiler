/* In the slice (original work, Apache-2.0); issue #1121.
   `(void *)(void *)0` is a null pointer but no null pointer constant
   (C17 6.3.2.3p3), so a conditional with it as an operand has type
   `void *` (6.5.15p6). The frontend pinned before #1168 took it for one,
   gave the conditional the other operand's type and miscompiled this
   unit; it is kept as a regression test of the fix.
   The form: an address sum built from the arithmetic on the conditional. The exit status is GCC's.
   expect-exit: 1 */
int a[8];
static int *p = (int *)((long)a + ((char *)((1 ? a : (void *)(void *)0) + 4) - (char *)a));
int main(void) { return (int)(p - a); }
