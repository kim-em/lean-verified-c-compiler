/* Outside the slice (original work, Apache-2.0): typedef names that are
   GNU builtins' reserved names, at file scope and in a block (see
   builtin-name-block.c).
   Refused by the driver's check of the syntax tree and the
   intake's check of the AST (Slice.checkBuiltinNames).
   expect: slice.builtin */
typedef int __builtin_xyz;
int main(void) { typedef int __builtin_t; __builtin_t v = 0; __builtin_xyz w = v; return w; }
