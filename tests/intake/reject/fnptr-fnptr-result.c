/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): a call through a pointer to a
   function returning a pointer to a function
   (Slice.checkIndirectRigid). The pointer may reach the environment's
   function, whose definition may leave the result's parameters open
   (`double (*)()`, C17 6.7.6.3p15).
   expect: slice.call */
static double half(double x) { return x / 2; }
static double (*pick(int i))(double) { (void)i; return half; }
int main(void) {
  double (*(*pk)(int))(double) = pick;
  return (int)pk(0)(84.0) - 42;
}
