/* Outside the slice (original work, Apache-2.0; decision 72): an
   integer-to-pointer conversion, which in the semantics may make an
   ambiguous pointer that TS 6010's user disambiguation would resolve.
   This checks the refusal of the conversion only: the equality below
   is not the relational use that restriction 3 is about.
   expect: slice.conv */
int a[2], b[2];
int f(unsigned long n) { int *p = (int *)n; return p == a + 2; }
