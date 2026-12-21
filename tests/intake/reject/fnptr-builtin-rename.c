/* Refused (original work, Apache-2.0), a regression fixture of #752:
   an __asm__ label on a GNU builtin's declaration
   (GCC ignores it and binds the builtin). LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
int __builtin_abs(int) __asm__("not_abs");
int (*p)(int) = __builtin_abs;
int main(void) { return p(-5) != 5; }
