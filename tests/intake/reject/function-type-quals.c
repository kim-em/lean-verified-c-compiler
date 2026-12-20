/* Outside the slice (original work, Apache-2.0): a function declared
   with a qualified function type, through a typedef (C17 6.7.3p9 leaves
   it undefined; GCC reads `const` there as the const attribute, and
   `volatile` as noreturn, which the intake refuses for itself). The frontend records the qualifiers
   (FunctionDecl.typeQuals, lean-c-frontend#384), and the intake refuses
   them (Slice.checkFunction).
   expect: slice.function */
typedef int FT(void);
const FT f;
int f(void) { return 0; }
int main(void) { return f(); }
