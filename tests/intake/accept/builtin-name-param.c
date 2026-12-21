/* A regression fixture (original work, Apache-2.0) of #752: a parameter and an automatic object named as GNU
   builtins.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
static int g(int __builtin_x) { return __builtin_x; }
int main(void) { int __builtin_constant_p = 0; return g(__builtin_constant_p); }
