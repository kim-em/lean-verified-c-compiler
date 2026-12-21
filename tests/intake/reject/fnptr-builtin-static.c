/* Outside the slice (original work, Apache-2.0): a GNU builtin's
   address in a static initialiser (see fnptr-builtin-local.c).
   expect: slice.builtin */
int __builtin_putchar(int);
typedef int (*P)(int);
static P p = __builtin_putchar;
int main(void) { return p(10) != 10; }
