/* A regression fixture (original work, Apache-2.0) of #752: a block-scope pointer named as a GNU builtin
   (a reserved name, C17 7.1.3p1); GCC calls what the declaration denotes
   (C17 6.2.1p4, 6.5.2.2p1), noop, which the result observes.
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
