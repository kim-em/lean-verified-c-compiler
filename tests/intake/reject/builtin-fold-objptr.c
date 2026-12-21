/* Outside the slice (original work, Apache-2.0): the object-pointer form
   of fnptr-builtin-fold.c. GCC chooses `&a`; the frontend's fold chooses
   `&b`. The explicit declaration of the builtin is refused.
   expect: slice.builtin */
int abs(int);
int __builtin_abs(int);
static int a = 1, b = 2;
static int *p = (__builtin_abs == abs) ? &a : &b;
int main(void) { return *p != 1; }
