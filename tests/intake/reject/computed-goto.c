/* Outside the slice (original work, Apache-2.0): GNU's computed goto,
   'goto *e' (GCC manual, Labels as Values), which lean-c-frontend gives a
   statement of its own since kim-em/lean-c-frontend#283
   (Stmt.computedGoto) that the semantics has no rule for. The operand is
   a parameter, so no label's address is taken in the unit.
   expect: slice.computed-goto */
int f(void *p) {
  goto *p;
}
