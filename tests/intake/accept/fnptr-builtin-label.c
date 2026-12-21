/* A regression fixture (original work, Apache-2.0) of #752: an ordinary function given a GNU builtin's
   reserved name (C17 7.1.3p1) by an __asm__ label, called directly.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
int h(int) __asm__("__builtin_abs");
int h(int x) { return x; }
int main(void) { return h(0); }
