/* Outside the first slice (original work, Apache-2.0): compound
   assignment whose computation type is complex (6.3.1.8p1), with only
   in-slice declarations: the object is an `int` and the complex operand
   is a constant (out of scope for the complex semantics,
   docs/C-SEMANTICS.md, *Complex types*).
   expect: slice.expr */
int d = 0;
void f(void) { d += 1.0i; }
