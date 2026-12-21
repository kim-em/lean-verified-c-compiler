/* Outside the slice (original work, Apache-2.0); issue #1121.
   `(void *)(void *)0` is a null pointer but no null pointer constant
   (C17 6.3.2.3p3), so a conditional with it as an operand has type
   `void *` (6.5.15p6). The frontend pinned before #1168 took it for one,
   gave the conditional the other operand's type and miscompiled this
   unit; it is kept as a regression test of the fix.
   Refused as a `void` lvalue, `*` of the `void *` conditional (slice.type), beside the GNU arithmetic on it, as GCC types it.
   expect: slice.type */
int a[4];
static char *r = (char *)&(1 ? a : (void *)(void *)0)[1];
int main(void) { return (int)(r - (char *)a); }
