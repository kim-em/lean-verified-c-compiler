/* Outside the slice (original work, Apache-2.0): a file-scope
   enumeration constant that is a GNU builtin's reserved name (see
   builtin-name-object.c).
   expect: slice.builtin */
enum { __builtin_abs = 5 };
int main(void) { return __builtin_abs != 5; }
