/* Outside the slice (original work, Apache-2.0): an explicit declaration
   of a GNU builtin. GCC binds `__builtin_abs` to `abs`, so the condition
   is true and `p` is `yes` (C17 6.5.9p6). The frontend folds it as a
   comparison of two distinct functions, choosing `no`, and leaves the
   slice nothing of the condition to check (fn-ptr F3a's twenty-second
   review). The declaration itself is refused.
   expect: slice.builtin */
int abs(int);
int __builtin_abs(int);
typedef int (*F)(int);
static int yes(int x) { return 1; }
static int no(int x) { return 0; }
static F p = (__builtin_abs == abs) ? yes : no;
int main(void) { return p(0) != 1; }
