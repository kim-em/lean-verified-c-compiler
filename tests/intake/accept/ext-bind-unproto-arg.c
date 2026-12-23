/* In the slice (original work, Apache-2.0): the 6.5.2.2p6 case of #1404
   (docs/C-SEMANTICS.md c17-1356-1). With only `int ext_klen();`
   declared, a first call through `int (*)()` passes a `void *`, which
   6.5.2.2p6's exceptions define for the foreign old-style
   `int ext_klen(s) char *s;` (accept-env/ext-bind-unproto-arg.c); a
   later call through `int (*)(char *)` passes a `char *`. Both are
   defined: the semantics checks each call, and every earlier one, against
   one definition (`C.ExtDefAgrees`), which the old-style definition of
   type `int (char *)` is. */
int putchar(int);
int ext_klen();
int (*ext_klen_ptr(void))(char *s);
int main(void) {
  char s[2] = "a";
  void *vp = s;
  int r = 0;
  if (vp == 0) r = ext_klen();
  int (*f)() = (int (*)())ext_klen_ptr();
  r = r + f(vp);
  int (*k)(char *) = ext_klen_ptr();
  r = r + k(s);
  putchar('0' + r);
  putchar('\n');
  return 0;
}
