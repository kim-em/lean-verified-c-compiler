/* Outside the slice (original work, Apache-2.0): a parameter and an
   automatic object named as GNU builtins (see builtin-name-block.c).
   Refused by the driver's check of the syntax tree and the
   intake's check of the AST (Slice.checkBuiltinNames).
   expect: slice.builtin */
static int g(int __builtin_x) { return __builtin_x; }
int main(void) { int __builtin_constant_p = 0; return g(__builtin_constant_p); }
