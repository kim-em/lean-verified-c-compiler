/* Outside the slice (original work, Apache-2.0): a pointer subtraction
   whose left operand stores into `x` and whose right operand reads `x`
   after a call. The operands are unsequenced (C17 6.5p3), but the call
   is sequenced (6.5.2.2p10), and `x` is 0 before the full expression,
   so an execution in which `peek` runs after
   the store orders the store before the read, which C17 defines, while
   `NoConflict` takes no account of the call's sequencing; the intake
   keeps the pair out (docs/C-SEMANTICS.md, *Subtraction in the intake*).
   expect: slice.call-order */
static int x;
static int a[2];
static int peek(void) { return x; }
long f(void) {
  x = 0;
  return ((x = 1), a + 1) - ((peek() && x), a);
}
