/* Outside the slice (original work, Apache-2.0); lean-c-frontend#400.
   __builtin_expect whose operand has a side effect: the pinned frontend
   keeps GCC's evaluation and the sequence points of a call
   (BuiltinLowering.sequencedArg) by lowering it to a statement
   expression, ({ (void) hint; value; }), which the slice refuses; with
   no side effect it is the converted operand
   (tests/intake/accept/builtins.c).
   expect: slice.expr */
int main(void) {
  int x = 0;
  if (__builtin_expect(x++, 0)) return 1;
  return x != 1;
}
