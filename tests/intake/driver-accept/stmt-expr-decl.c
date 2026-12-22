/* Accepted (original work, Apache-2.0); issues #980 and #1135. The former
   witness of driver.stmt-expr-decl, retired: sizeof of a statement
   expression whose last block item is a typedef declaration after an
   expression statement. GCC 11 and 14 skip the declaration and give the
   size of the expression's type, 8, and so does the pinned
   lean-c-frontend at d4fe3bf7 (a467f1b8 typed it void, 1). Each check
   sets a bit of the status when its value is not GCC's: the witness; the
   typedef before the expression (8); other declarations GCC skips (a tag,
   a prototype, one with external linkage, a function through a typedef);
   the other observing operands (an alignof, typeof, whose type is checked
   to be exactly long through a pointer to it, and _Generic); and last
   declarations of objects, which GCC
   does not skip (void, 1); and a skipped declaration with an
   __attribute__((assume(1))) statement after or before it, in which GCC
   14, as GCC 13 and later do, and the frontend take the attribute
   statement as a statement, so the result is void (1), where GCC 11,
   which ignores assume, gives 8: the status is GCC 14's (0), not GCC
   11's (32), as the GNU extension values follow GCC 14 (#1135); and
   after the skipped declaration an attribute GCC ignores (unused) or a
   null statement, which both skip (8), and a labelled null statement,
   which ends the search (void, 1).
   expect-exit: 0 */
typedef int F(void);
int main(void) {
  return (sizeof (({ 1L; typedef int T; })) != 8)
    | (sizeof (({ typedef int T; 1L; })) != 8) << 1
    | (sizeof (({ 1L; struct S; })) != 8) << 2
    | (sizeof (({ 1L; int h(void); })) != 8) << 2
    | (sizeof (({ 1L; extern int e; })) != 8) << 2
    | (sizeof (({ 1L; F g; })) != 8) << 2
    | (__alignof__(({ 1L; typedef int T; })) != 8) << 3
    | (_Generic((__typeof__(({ 1L; typedef int T; })) *)0, long *: 0, default: 1)) << 3
    | (_Generic(({ 1L; typedef int T; }), long: 0, default: 1)) << 3
    | (sizeof (({ 1L; int x; })) != 1) << 4
    | (sizeof (({ 1L; static int z; })) != 1) << 4
    | (sizeof (({ 1L; typedef int T; __attribute__((assume(1))); })) != 1) << 5
    | (sizeof (({ 1L; __attribute__((assume(1))); typedef int T; })) != 1) << 5
    | (sizeof (({ 1L; typedef int T; __attribute__((unused)); })) != 8) << 6
    | (sizeof (({ 1L; typedef int T; ; })) != 8) << 6
    | (sizeof (({ 1L; typedef int T; L: ; })) != 1) << 6;
}
