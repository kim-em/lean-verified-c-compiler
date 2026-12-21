/* A regression fixture (original work, Apache-2.0) of #752: an object whose __asm__ label is a GNU
   builtin's reserved name.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
int x __asm__("__builtin_abs") = 0;
int main(void) { return x; }
