/* Outside the slice (original work, Apache-2.0): a GNU builtin's
   reserved name among the other C names of an object's symbol
   (sharedGlobals; see builtin-name-object.c).
   expect: slice.builtin */
extern int a __asm__("other");
extern int __builtin_xyz __asm__("other");
int main(void) { return 0; }
