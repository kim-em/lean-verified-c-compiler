/* Outside the slice (original work, Apache-2.0): a K&R definition of a function with a prototype.
   expect: slice.function */
static int f(int);
static int f(a) int a; { return a; }
int main(void) { return f(0); }
