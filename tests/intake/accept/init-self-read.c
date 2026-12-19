/* Outside the first slice (original work, Apache-2.0). An initialiser
   after the first reads the object it initialises: lean-c-frontend
   (since 63fa194, lean-c-frontend#166) evaluates it into a temporary
   before every store of the object, so it reads a[0] before a[0] = 1
   (an indeterminate value); gcc 11 -O0 reads it after, so f returns 1
   (the program exits 0). Following GCC (decision 43), such a value is
   refused (docs/COMPLETENESS.md).
   expect: slice.init-order */
int f(void) {
  int a[2] = {1, a[0]};
  return a[1];
}
int main(void) { return f() - 1; }
