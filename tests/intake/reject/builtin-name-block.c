/* Outside the slice (original work, Apache-2.0): a block-scope pointer
   named as a GNU builtin (a reserved name, C17 7.1.3p1). GCC calls what
   the declaration denotes (C17 6.2.1p4, 6.5.2.2p1) and returns 0; the
   pinned frontend calls the builtin by its spelling, a trap (fn-ptr F3a's
   twenty-fourth review). The driver refuses the declaration.
   Refused by the driver's check of the syntax tree and the
   intake's check of the AST (Slice.checkBuiltinNames).
   expect: slice.builtin */
static void noop(void) {}
int main(void) {
  void (*__builtin_trap)(void) = noop;
  __builtin_trap();
  return 0;
}
