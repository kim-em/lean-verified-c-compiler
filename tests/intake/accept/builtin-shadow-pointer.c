/* A regression fixture (original work, Apache-2.0) of #752: issue #752, lean-c-frontend#477's first
   reproducer: a local function pointer named like a builtin hides it;
   GCC 14 calls noop, which the result observes.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
static int called;
static void noop(void) { called = 1; }
int main(void) {
  void (*__builtin_trap)(void) = noop;
  __builtin_trap();
  return called != 1;
}
