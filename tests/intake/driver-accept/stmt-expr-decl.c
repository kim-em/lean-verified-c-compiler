/* Accepted (original work, Apache-2.0); issues #980 and #1135. The former
   witness of driver.stmt-expr-decl, retired: sizeof of a statement
   expression whose last block item is a typedef declaration after an
   expression statement. GCC 11 and 14 skip the declaration and give the
   size of the expression's type, 8, and so does the pinned
   lean-c-frontend (the pins before 650ee909 typed it void, 1). The
   neighbours each set a bit of the status when their value is not GCC's:
   other declarations GCC skips (a tag, a prototype, one with external
   linkage, a function through a typedef), the other observing operands
   (an alignof, typeof, _Generic), and last declarations of objects,
   which GCC does not skip (void, 1).
   expect-exit: 8 */
typedef int F(void);
int main(void) {
  return sizeof (({ 1L; typedef int T; }))
    | (sizeof (({ 1L; struct S; })) != 8) << 4
    | (sizeof (({ 1L; int h(void); })) != 8) << 4
    | (sizeof (({ 1L; extern int e; })) != 8) << 4
    | (sizeof (({ 1L; F g; })) != 8) << 4
    | (__alignof__(({ 1L; typedef int T; })) != 8) << 5
    | (sizeof (__typeof__(({ 1L; typedef int T; }))) != 8) << 5
    | (_Generic(({ 1L; typedef int T; }), long: 0, default: 1)) << 5
    | (sizeof (({ 1L; int x; })) != 1) << 6
    | (sizeof (({ 1L; static int z; })) != 1) << 6;
}
