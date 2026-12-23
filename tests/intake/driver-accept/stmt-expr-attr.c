/* Accepted (original work, Apache-2.0); issues #997 and #1135. The former
   witness of driver.stmt-expr-attr, retired: sizeof of a statement
   expression whose last block item is a GNU attribute statement after an
   expression statement. GCC 14 gives the statement expression the type
   void, so the size is 1, and so does the pinned lean-c-frontend at
   d4fe3bf7 (a467f1b8 took the attribute statement for a null statement,
   8). The neighbours each set a bit of the status when their value is not
   GCC 14's: assume(1), which GCC 14 honours (void, 1) and GCC 11 ignores
   (8), so the status is GCC 14's, not the host gcc's; attributes GCC
   ignores, which leave a null statement (8); the attribute statement
   first (8); the other observing operands (an alignof, typeof,
   _Generic); a labelled attribute statement and a declaration before it
   (void, 1); and a statement expression nested in a discarded item (4).
   expect-exit: 1 */
int main(void) {
  return sizeof (({ 1L; __attribute__((fallthrough)); }))
    | (sizeof (({ 1L; __attribute__((assume(1))); })) != 1) << 1
    | (sizeof (({ 1L; __attribute__((unused)); })) != 8) << 2
    | (sizeof (({ 1L; __attribute__(()); })) != 8) << 2
    | (sizeof (({ __attribute__((fallthrough)); 1L; })) != 8) << 2
    | (__alignof__(({ 1L; __attribute__((fallthrough)); })) != 1) << 3
    | (sizeof (__typeof__(({ 1L; __attribute__((fallthrough)); }))) != 1) << 3
    | (_Generic(({ 1L; __attribute__((fallthrough)); }), long: 1, default: 0)) << 3
    | (sizeof (({ 1L; L: __attribute__((fallthrough)); })) != 1) << 4
    | (sizeof (({ 1L; typedef int T; __attribute__((fallthrough)); })) != 1) << 4
    | (sizeof (({ ({ 1L; __attribute__((fallthrough)); }); 2; })) != 4) << 5;
}
