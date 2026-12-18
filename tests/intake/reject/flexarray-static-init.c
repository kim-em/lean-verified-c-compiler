/* Outside the slice (original work, Apache-2.0): GCC's static
   initialisation of a flexible array member (a GNU extension), which
   lean-c-frontend accepts since kim-em/lean-c-frontend#214
   (GlobalInit.flexCount): the object extends past sizeof its type, which
   no rule of the semantics allocates. The structure with a flexible
   array member is outside the slice too (slice.type).
   expect: slice.init */
struct S { int n; int a[]; };
struct S s = {2, {3, 4}};
int f(void) { return s.n; }
