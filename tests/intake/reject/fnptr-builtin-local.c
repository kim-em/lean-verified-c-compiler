/* Refused (original work, Apache-2.0), a regression fixture of #752:
   the address of a GNU builtin (GCC binds
   `__builtin_memcpy` as a value to the library's `memcpy`). LeanCFrontend 650ee909 refuses the declaration (lean-c-frontend#477):
   GCC 14's call is the builtin's or the declared function's, depending on
   the declaration and the optimisation level. F3a's own builtin-name
   guard is retired (ruling 887).
   expect: unsupported.builtin-redeclaration (frontend) */
void *__builtin_memcpy(void *, const void *, unsigned long);
typedef void *(*M)(void *, const void *, unsigned long);
int main(void) {
  M p = __builtin_memcpy;
  char a = 1, b = 0;
  p(&b, &a, 1);
  return b != 1;
}
