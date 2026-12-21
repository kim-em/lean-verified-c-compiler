/* Rejected by the frontend (original work, Apache-2.0); lean-c-frontend#482.
   A call of __builtin_alloca where a declaration with external linkage
   names it: GCC calls the builtin or the declared function, depending on
   the declaration and the optimisation level, so the pinned frontend
   refuses the use (as reject/builtin-redeclaration.c for strlen), before
   the driver's profile class alloca would.
   expect: unsupported.builtin-redeclaration (frontend) */
extern void *__builtin_alloca(unsigned long);
int main(void) { void *p = __builtin_alloca(16); return p == 0; }
