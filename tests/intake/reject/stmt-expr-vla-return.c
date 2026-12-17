/* Outside the slice: a jump out of a statement expression in a `return`
   to a label still in a VLA's scope, which then reads it (original
   work, Apache-2.0; decision 72, issue #299). The semantics frees the
   VLA `a` on the jump though the label is in its scope; the driver's
   frontend profile has no VLAs, and statement expressions are outside
   the slice.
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
