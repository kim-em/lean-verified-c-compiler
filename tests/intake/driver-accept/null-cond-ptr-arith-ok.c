/* In the slice (original work, Apache-2.0); issue #1121. Pointer
   arithmetic on a conditional of two pointers of the same type in a
   static initialiser, which a temporary refusal of #1121's would have
   refused, is correct C and admitted. The exit status is GCC's.
   expect-exit: 1 */
int a[4];
static int *p = (1 ? a : a) + 1;
int main(void) { return (int)(p - a); }
