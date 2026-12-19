/* Outside the slice (original work, Apache-2.0): a call through a
   pointer to a function with seven parameters (the slice passes at most
   six parameters, all in registers: Bounds).
   expect: bounds.params */
static int f7(int a, int b, int c, int d, int e, int f, int g) { return a + g; }
int main(void) { int (*p)(int, int, int, int, int, int, int) = f7; return p(0, 0, 0, 0, 0, 0, 0); }
