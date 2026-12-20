/* Outside the first slice (original work, Apache-2.0). An initialiser
   after the first reads the object it initialises, with no zero or string
   step in the list. lean-c-frontend evaluates each value at its own step,
   in place (its decision 56, lean-c-frontend#318), so gcc 11 -O0 and the
   lowering read a[0] after a[0] = 1 and f returns 1 (the program would
   exit 0). The semantics evaluates an initialiser's values in any order
   (Step.initEarly), as C17 6.7.9p23 allows (a value with an implicit
   conversion as if by assignment only as the head step; this one has
   none), so it may read a[0] before
   its store: an unspecified value in C17 (6.3.2.1p2 does not apply: a
   has an initializer, and a[0] decays a, taking its address, 6.3.2.1p3),
   an indeterminate one in the semantics, copied into a[1], and returning
   it is undefined (docs/C-SEMANTICS.md, c17-147). The intake refuses
   every read of the object in an initialiser it checks by subobject
   steps (Slice.selfReadAt?; a whole-object store, int x = x + 1;, is not
   checked).
   expect: slice.init-order */
int f(void) {
  int a[2] = {1, a[0]};
  return a[1];
}
int main(void) { return f() - 1; }
