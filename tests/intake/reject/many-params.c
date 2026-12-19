/* Outside the source domain (original work, Apache-2.0): a function with
   23 parameters; a call passes at most 22, six in registers and sixteen
   on the stack (Bounds). -fsyntax-only rejects it as compilation does.
   expect: bounds.params */
int f(int a0, int a1, int a2, int a3, int a4, int a5, int a6, int a7, int a8, int a9, int a10, int a11, int a12, int a13, int a14, int a15, int a16, int a17, int a18, int a19, int a20, int a21, int a22) { return a0 + a22; }
