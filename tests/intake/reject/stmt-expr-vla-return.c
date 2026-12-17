/* Outside the slice: a VLA in a statement expression in a `return`,
   left by a `break` (original work, Apache-2.0; decision 72, issue
   #299). The semantics frees the VLAs while still in their scope; the
   driver's frontend profile has no VLAs, and statement expressions are
   outside the slice.
   expect: profile.vla (frontend) */
int f(int n) {
  for (;;) {
    int a[n];
    a[0] = 1;
    return ({ int b[n]; b[0] = 2; if (n) break; b[0]; }) + a[0];
  }
  return 0;
}
int main(void) { return f(1); }
