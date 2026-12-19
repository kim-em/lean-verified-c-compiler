/* Outside the source domain (original work, Apache-2.0): a block-scope
   static object whose identifier is `str`. The frontend names it
   `str.N`, labelled `tag.str.N`, which in a unit whose tag ends in `.`
   would be the label `tag'..str.N` of a string literal of the unit whose
   tag is one `.` shorter (Names.blockStatic; docs/TRUST.md, Totality's
   domain). Every other identifier `Names.nameOk` takes is taken
   (accept/block-static.c).
   expect: names.symbol */
int f(void) {
  static int str = 1;
  return str++;
}
