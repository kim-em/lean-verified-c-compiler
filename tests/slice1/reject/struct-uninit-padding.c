/* Outside the slice: an automatic structure without an initialiser,
   whose padding a character-typed read could see (original work,
   Apache-2.0).
   expect: slice1.init */
struct s { char c; int i; };
union view { struct s *s; unsigned char *b; };
int f(void) {
  struct s v;
  v.c = 1;
  v.i = 2;
  union view w = { &v };
  return w.b[1] == 0;
}
