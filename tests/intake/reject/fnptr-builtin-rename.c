/* Outside the slice (original work, Apache-2.0): an __asm__ label on a
   GNU builtin's declaration. GCC ignores it and binds the builtin (the
   pointer below holds `abs`); the slice's designator would follow the
   label to `not_abs` (fn-ptr F3a's twenty-first review).
   expect: slice.builtin */
int __builtin_abs(int) __asm__("not_abs");
int (*p)(int) = __builtin_abs;
int main(void) { return p(-5) != 5; }
