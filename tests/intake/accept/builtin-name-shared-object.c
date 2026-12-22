/* A regression fixture (original work, Apache-2.0) of #752: a GNU builtin's reserved name among the
   other C names of an object's symbol.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
extern int a __asm__("other");
extern int __builtin_xyz __asm__("other");
int main(void) { return 0; }
