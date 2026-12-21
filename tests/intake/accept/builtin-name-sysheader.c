/* A regression fixture (original work, Apache-2.0) of #752: a GNU builtin's name declared in a system
   header (the line marker's flag 3); GCC calls keep and returns 0.
   With LeanCFrontend 650ee909 a declaration of the name hides the builtin
   (lean-c-frontend#477), and lean-cc runs it as GCC's (fn-ptr F3a; its
   own builtin-name guard is retired, ruling 887). */
# 1 "vendor.h" 1 3
static unsigned keep(unsigned x) { return x; }
static unsigned (*__builtin_bswap32)(unsigned) = keep;
int main(void) { return __builtin_bswap32(1u) != 1u; }
