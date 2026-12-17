/* Outside the first slice (original work, Apache-2.0).
   The GNU form of inline-only-definition-with-foreign-external-definition
   (ResolveOK.inlineExt): extern inline with gnu_inline, called by main.
   expect: slice.function */
extern inline __attribute__((gnu_inline)) int sq(int x) { return x * x; }
int main(void) { return sq(2); }
