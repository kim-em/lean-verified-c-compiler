/* Outside the slice (original work, Apache-2.0): a GNU builtin's
   address in a static table (see fnptr-builtin-local.c).
   expect: slice.builtin */
int __builtin_abs(int);
typedef int (*A)(int);
static int neg(int x) { return -x; }
static A t[2] = { neg, __builtin_abs };
int main(void) { return t[1](-3) != 3; }
