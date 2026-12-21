/* Refused (original work, Apache-2.0), a regression fixture of #752:
   a GNU builtin's address in a static initialiser. LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
int __builtin_putchar(int);
typedef int (*P)(int);
static P p = __builtin_putchar;
int main(void) { return p(10) != 10; }
