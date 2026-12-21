/* A regression fixture (original work, Apache-2.0) of #752: a block-scope enumeration constant named as
   a GNU builtin, read.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
int main(void) { enum { __builtin_popcount = 0 }; return __builtin_popcount; }
