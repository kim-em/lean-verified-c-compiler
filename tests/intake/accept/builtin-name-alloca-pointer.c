/* A regression fixture (original work, Apache-2.0) of #752: a local function pointer named
   `__builtin_alloca`, called (GCC calls f).
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
static int called;
static void *f(unsigned long n) { called = 1; return 0; }
int main(void) { void *(*__builtin_alloca)(unsigned long) = f; __builtin_alloca(4); return called != 1; }
