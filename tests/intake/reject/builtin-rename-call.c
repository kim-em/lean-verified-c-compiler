/* Outside the slice (original work, Apache-2.0): the direct-call form of
   fnptr-builtin-rename.c. GCC's call of a renamed builtin is the
   builtin's; lowering the direct call would call `not_abs`.
   expect: slice.builtin */
int __builtin_abs(int) __asm__("not_abs");
int main(void) { return __builtin_abs(-5) != 5; }
