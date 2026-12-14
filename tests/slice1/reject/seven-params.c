/* Outside the source domain (original work, Apache-2.0): a function with
   seven parameters; the first slice passes at most six, all in registers
   (Bounds1). -fsyntax-only rejects it as compilation does.
   expect: bounds1.params */
int f(int a, int b, int c, int d, int e, int g, int h) { return a + h; }
