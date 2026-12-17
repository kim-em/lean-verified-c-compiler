/* Outside the first slice (original work, Apache-2.0): compound
   assignment with a complex computation type, to a complex object
   (out of scope for the complex semantics, docs/C-SEMANTICS.md,
   *Complex types*).
   expect: slice.type */
double _Complex z;
void f(void) { z += 2.0; }
