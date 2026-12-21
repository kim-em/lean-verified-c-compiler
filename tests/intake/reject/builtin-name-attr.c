/* Refused (original work, Apache-2.0), a regression fixture of #752:
   an alias attribute naming a GNU builtin, whose
   definition is here too. LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
int __builtin_x(int a) { return a; }
int f(int) __attribute__((alias("__builtin_x")));
int main(void) { return f(0); }
