/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): a call with an argument through a
   pointer to a function type without a prototype (`int (*)()`,
   Slice.checkIndirectRigid), here a `void *` for an old-style definition
   `int ext_klen(s) char *s;` the environment may have, defined by an
   exception of C17 6.5.2.2p6. Without a contract type the semantics may
   fix `ext_klen`'s type as `int (void *)` at that call, against which
   the later call through `int (*)(char *)`, defined for the actual
   definition, is undefined. fn-ptr F3e admitted the call before #1404.
   expect: slice.call */
int ext_klen(char *s);
int (*ext_klen_ptr(void))(char *s);
int main(void) {
  char s[2] = "a";
  void *vp = s;
  int (*f)() = (int (*)())ext_klen_ptr();
  int (*k)(char *) = ext_klen_ptr();
  return f(vp) + k(s) + ext_klen(s);
}
