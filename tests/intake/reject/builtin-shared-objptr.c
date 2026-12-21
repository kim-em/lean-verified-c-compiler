/* Outside the slice (original work, Apache-2.0): the object-pointer form
   of fnptr-builtin-shared.c. GCC chooses `&y`; the frontend's fold
   chooses `&n`. The builtin's shared-name declaration is refused.
   expect: slice.builtin */
int a(int) __asm__("other");
int __builtin_abs(int) __asm__("other");
int abs(int);
int y = 1, n = 2;
int *p = (__builtin_abs == abs) ? &y : &n;
int main(void) { return *p != 1; }
