/* A regression fixture (original work, Apache-2.0) of #752: typedef names that are GNU builtins' reserved
   names, at file scope and in a block.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
typedef int __builtin_xyz;
int main(void) { typedef int __builtin_t; __builtin_t v = 0; __builtin_xyz w = v; return w; }
