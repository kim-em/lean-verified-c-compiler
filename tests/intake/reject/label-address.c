/* Outside the slice (original work, Apache-2.0): GNU's address of a
   label, '&&label' (GCC manual, Labels as Values), which lean-c-frontend
   gives a node of its own since kim-em/lean-c-frontend#283
   (ExprNode.labelAddr) that the semantics has no rule for.
   expect: slice.label-address */
void *f(void) {
L:
  return &&L;
}
