/* A regression fixture (original work, Apache-2.0) of #752: an ordinary comparison of a library
   function with itself in a static initialiser (`abs == abs`).
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
#include <stdlib.h>
static int yes(int x){return 1;} static int no(int x){return 0;}
static int (*p)(int) = (abs == abs) ? yes : no;
int main(void) { return p(0) != 1; }
