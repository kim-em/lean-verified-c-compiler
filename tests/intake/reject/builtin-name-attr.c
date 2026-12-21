/* Outside the slice (original work, Apache-2.0): an alias attribute
   naming a GNU builtin (see builtin-name-block.c), whose definition here
   is refused too.
   expect: slice.builtin */
int __builtin_x(int a) { return a; }
int f(int) __attribute__((alias("__builtin_x")));
int main(void) { return f(0); }
