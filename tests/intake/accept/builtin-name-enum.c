/* A regression fixture (original work, Apache-2.0) of #752: a file-scope enumeration constant that is a GNU
   builtin's reserved name.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
enum { __builtin_abs = 5 };
int main(void) { return __builtin_abs != 5; }
