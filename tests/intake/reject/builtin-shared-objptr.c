/* Refused (original work, Apache-2.0), a regression fixture of #752:
   the object-pointer form of fnptr-builtin-shared.c. LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
int a(int) __asm__("other");
int __builtin_abs(int) __asm__("other");
int abs(int);
int y = 1, n = 2;
int *p = (__builtin_abs == abs) ? &y : &n;
int main(void) { return *p != 1; }
