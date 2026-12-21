/* Original work, Apache-2.0; issue #997. expect: driver.stmt-expr-attr
   sizeof of a statement expression whose last block item is a GNU
   attribute statement after an expression statement: GCC 11 and 14 give
   the statement expression the type void, so the size is 1; the pinned
   lean-c-frontend (a467f1b8) takes the attribute statement for a null
   statement and the type as the expression's, 8. The driver refuses it
   (Driver/GnuFold.lean) until the frontend's fix. With NEIGHBOUR defined
   (accept/stmt-expr-attr-neighbour.c) the operands are the closest ones
   the frontend gets right: the attribute statement before the expression
   (8), and a last null statement (8), and the unit compiles. The program
   exits 0 when each size is GCC's. */
int main(void) {
#ifndef NEIGHBOUR
  return sizeof (({ 1L; __attribute__((fallthrough)); })) != 1; /* trigger */
#else
  return (sizeof (({ __attribute__((fallthrough)); 1L; })) != 8) | (sizeof (({ 1L; ; })) != 8) << 1;
#endif
}
