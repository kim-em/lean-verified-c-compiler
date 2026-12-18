/* Outside the slice (original work, Apache-2.0): __builtin_fabsf, which
   lean-c-frontend gives the fabs node at float (kim-em/lean-c-frontend#230;
   before, fabs was only of double). The floating builtins are refused
   whatever their type (ExprNode.forbidden?), and the semantics has a
   rule for fabs on double only (Red.fltBuiltin; NodeInSlice asks for
   double, so once its operand is a value fabsf is stuck there, not
   undefined; the operand itself is evaluated first and can be).
   expect: slice.expr */
float f(float x) { return __builtin_fabsf(x); }
