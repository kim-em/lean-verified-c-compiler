/* Outside the first slice (original work, Apache-2.0): the address of a
   string literal in a static initialiser, whose relocation names the
   literal's symbol `.str.N`, which is no identifier (`Names.check`).
   expect: names.symbol */
const char *s = "hi";
int f(void) { return s[0]; }
