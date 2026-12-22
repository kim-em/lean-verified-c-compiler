/* Rejected by the frontend (original work, Apache-2.0); issue #752,
   lean-c-frontend#477. A call of a builtin whose name a function with
   external linkage declares: GCC 14 calls the builtin or the function
   depending on the declaration's type, so the pinned frontend refuses
   the use.
   expect: unsupported.builtin-redeclaration (frontend) */
unsigned long __builtin_strlen(const char *);
int main(void) { return __builtin_strlen("ab") != 2; }
