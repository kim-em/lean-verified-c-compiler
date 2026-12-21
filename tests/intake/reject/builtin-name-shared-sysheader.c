/* Outside the slice (original work, Apache-2.0): fnptr-builtin-shared.c
   with the symbol's owner an unused internal function of a system header
   (see builtin-name-sysheader.c): pruning it took the builtin's
   shared-name declaration with it (fn-ptr F3a's twenty-fourth review).
   Refused by the driver's check of the syntax tree and the
   intake's check of the AST (Slice.checkBuiltinNames).
   expect: slice.builtin (header) */
# 1 "vendor.h" 1 3
static int owner(int) __asm__("other");
static int owner(int x) { return x; }
int __builtin_abs(int) __asm__("other");
int abs(int);
typedef int (*F)(int);
static int yes(int x) { return 1; }
static int no(int x) { return 0; }
static F p = (__builtin_abs == abs) ? yes : no;
int main(void) { return p(0) != 1; }
