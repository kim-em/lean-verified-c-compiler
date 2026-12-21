/* A regression fixture (original work, Apache-2.0) of #752: the address of a static definition named as
   a GNU builtin.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
int abs(int);
static int __builtin_abs(int x) { return 7; }
static int (*p)(int) = __builtin_abs;
int main(void) { return p(-5) != 7; }
