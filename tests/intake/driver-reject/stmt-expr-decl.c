/* Original work, Apache-2.0; issue #980. expect: driver.stmt-expr-decl
   sizeof of a statement expression whose last block item is a typedef
   declaration after an expression statement: GCC 11 and 14 skip the
   declaration and give the size of the expression's type, 8; the pinned
   lean-c-frontend (a467f1b8) types the statement expression void, so the
   size is 1. The driver refuses it (Driver/GnuFold.lean) until the
   frontend's fix. With NEIGHBOUR defined (accept/stmt-expr-decl-neighbour.c)
   the operands are the closest ones the frontend gets right: the typedef
   before the expression (8), and a last declaration of an object, which
   GCC does not skip (void, 1), and the unit compiles. The program exits
   0 when each size is GCC's. */
int main(void) {
#ifndef NEIGHBOUR
  return sizeof (({ 1L; typedef int T; })) != 8; /* trigger */
#else
  return (sizeof (({ typedef int T; 1L; })) != 8) | (sizeof (({ 1L; int x; })) != 1) << 1;
#endif
}
