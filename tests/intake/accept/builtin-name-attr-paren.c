/* A regression fixture (original work, Apache-2.0) of #752: a GNU builtin's name in a parenthesised
   attribute argument, and the builtin called.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
extern int f(void) __attribute__((deprecated(("__builtin_popcount"))));
int main(void) { return __builtin_popcount(3) - 2; }
