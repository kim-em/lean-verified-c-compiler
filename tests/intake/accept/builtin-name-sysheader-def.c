/* A regression fixture (original work, Apache-2.0) of #752: a system header's static definition
   named as a GNU builtin, called (GCC calls it, copying nothing; returns 0).
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
# 1 "vendor.h" 1 3
static void *__builtin_memcpy(void *d, const void *s, unsigned long n) { return d; }
# 1 "demo.c" 2
int main(void) { char a = 1, b = 0; __builtin_memcpy(&b, &a, 1); return b; }
