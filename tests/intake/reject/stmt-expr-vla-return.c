/* Outside the slice: a jump out of a statement expression in a `return`
   to a label still in a VLA's scope, which then reads it (original
   work, Apache-2.0; decision 72, issue #299). Issue #299 is against the
   VLA semantics of #157, which frees `a` on the jump though the label is
   in its scope; here the driver's frontend profile refuses every VLA.
   expect: profile.vla (frontend) */
int f(int n) {
  int a[n];
  a[0] = 1;
  {
    return ({ int b[n]; b[0] = 2; if (n) goto out; b[0]; }) + a[0];
  }
out:
  return a[0];
}
int main(void) { return f(1); }
