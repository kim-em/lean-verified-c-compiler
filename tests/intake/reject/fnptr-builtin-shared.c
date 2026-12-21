/* Refused (original work, Apache-2.0), a regression fixture of #752:
   fnptr-builtin-fold.c with an ordinary
   declaration first owning the builtin's symbol. LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
int a(int) __asm__("other");
int __builtin_abs(int) __asm__("other");
int abs(int);
typedef int (*F)(int);
static int yes(int x) { return 1; }
static int no(int x) { return 0; }
static F p = (__builtin_abs == abs) ? yes : no;
int main(void) { return p(0) != 1; }
