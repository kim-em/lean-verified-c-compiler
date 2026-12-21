/* Outside the slice (original work, Apache-2.0): an object whose
   __asm__ label is a GNU builtin's reserved name (see
   builtin-name-object.c).
   expect: slice.builtin */
int x __asm__("__builtin_abs") = 0;
int main(void) { return x; }
