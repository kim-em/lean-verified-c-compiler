/* Outside the first slice (original work, Apache-2.0): a goto that jumps
   into the scope of x past its initialisation, which would leave x
   indeterminate where the program reads it (C17 6.8.6.1p1 allows the
   jump; the slice refuses it, so every initialised object is initialised
   before it is used).
   expect: slice1.jump-init */
int f(int n) {
  if (n) goto in;
  {
    int x = 5;
  in:
    return x;
  }
}
int main(void) { return f(0); }
