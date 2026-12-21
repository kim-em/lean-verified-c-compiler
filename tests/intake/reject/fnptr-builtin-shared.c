/* Outside the slice (original work, Apache-2.0): fnptr-builtin-fold.c with
   an ordinary declaration first owning the builtin's symbol, so the
   builtin's declaration is one of the program's shared-name declarations,
   not a canonical one. GCC ignores the conflicting rename and binds
   `__builtin_abs` to `abs`, choosing `yes`; the frontend's fold chooses
   `no` (fn-ptr F3a's twenty-third review). The declaration is refused.
   expect: slice.builtin */
int a(int) __asm__("other");
int __builtin_abs(int) __asm__("other");
int abs(int);
typedef int (*F)(int);
static int yes(int x) { return 1; }
static int no(int x) { return 0; }
static F p = (__builtin_abs == abs) ? yes : no;
int main(void) { return p(0) != 1; }
