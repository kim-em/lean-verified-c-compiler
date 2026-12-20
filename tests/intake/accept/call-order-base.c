/* Original work, Apache-2.0. A store to an element of a named array, or
   to a member of a named structure, around a call, with a write to
   another variable that may be unsequenced with it (C17 6.5.2.2p10): the
   two designate distinct objects, so they need no order to avoid a
   conflict on one scalar object (6.5p2), and this is defined. The intake
   sees it through the variable
   each access is part of (Slice.Expr.baseName?; docs/C-SEMANTICS.md,
   slice.call-order). */
static char buf[8];
static int len;
static struct { int a; char b[4]; } s;
static int calls;
static char next(void) { calls++; return (char)('a' + calls); }
int main(void) {
  buf[len++] = next();
  buf[len++] = next();
  s.b[len++] = next();
  if (len != 3)
    return 3;
  (&s)->a = (len = 7) + next();
  if (len != 7 || buf[0] != 'b' || buf[1] != 'c' || s.b[2] != 'd' || s.a != 7 + 'e')
    return 1;
  return calls == 4 ? 0 : 2;
}
