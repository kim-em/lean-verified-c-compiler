/* Refused (original work, Apache-2.0), a regression fixture of #752:
   the object-pointer form of fnptr-builtin-fold.c. LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
int abs(int);
int __builtin_abs(int);
static int a = 1, b = 2;
static int *p = (__builtin_abs == abs) ? &a : &b;
int main(void) { return *p != 1; }
