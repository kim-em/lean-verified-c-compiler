/* Outside the source domain (original work, Apache-2.0): a function with
   seven parameters; the slice passes at most six, all in registers
   (Bounds). -fsyntax-only rejects it as compilation does.
   expect: bounds.params */
int f(int a, int b, int c, int d, int e, int g, int h) { return a + h; }
