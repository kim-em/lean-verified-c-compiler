/* Outside the slice (original work, Apache-2.0): an ordinary function
   given a GNU builtin's reserved name (C17 7.1.3p1) by an __asm__ label.
   It is refused at its declaration, for the label; a direct call, not
   the designator's value, so that only the declaration's check applies.
   expect: slice.builtin */
int h(int) __asm__("__builtin_abs");
int h(int x) { return x; }
int main(void) { return h(0); }
