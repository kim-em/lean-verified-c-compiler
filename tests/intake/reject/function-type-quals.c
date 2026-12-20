/* Outside the slice (original work, Apache-2.0): a function declared
   with a qualified function type, through a typedef (C17 6.7.3p9 leaves
   it undefined; GCC reads `volatile` there as noreturn and `const` as
   the const attribute). The frontend records the qualifiers
   (FunctionDecl.typeQuals, lean-c-frontend#384), and the intake refuses
   them (Slice.checkFunction).
   expect: slice.function */
typedef int FT(void);
volatile FT f;
int f(void) { return 0; }
int main(void) { return f(); }
