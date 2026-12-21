/* Outside the slice (original work, Apache-2.0); issue #1121.
   `(void *)(void *)0` is a null pointer but no null pointer constant
   (C17 6.3.2.3p3), so a conditional with it as an operand has type
   `void *` (6.5.15p6). The frontend pinned before #1168 took it for one,
   gave the conditional the other operand's type and miscompiled this
   unit; it is kept as a regression test of the fix.
   Refused as arithmetic on the `void *` conditional, a GNU extension (slice.expr), as GCC types it.
   expect: slice.expr */
int a[4];
struct s { int k; char *r; };
static struct s t[1] = { { 0, (char *)((1 ? a : (void *)(void *)0) + 1) } };
int main(void) { return (int)(t[0].r - (char *)a); }
