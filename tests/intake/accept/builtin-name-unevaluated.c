/* A regression fixture (original work, Apache-2.0) of #752: an object declared in an unevaluated operand,
   named as a GNU builtin.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
int main(void) {
  return _Generic(0, default: 0,
                  double: ({ extern int __builtin_xyz; 1; }));
}
