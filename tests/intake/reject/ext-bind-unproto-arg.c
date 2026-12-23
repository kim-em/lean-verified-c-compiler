/* Outside the slice since #1404 (original work, Apache-2.0; decision
   72, docs/C-SEMANTICS.md c17-1356-1): a call with an argument through a
   pointer to a function type without a prototype (`int (*)()`,
   Slice.checkIndirectRigid). Here the argument is a `void *`, passed to
   an old-style definition `int ext_klen(s) char *s;` that the
   environment may have, and the call is defined by an exception of C17
   6.5.2.2p6. The unit declares `ext_klen` without a prototype and keeps
   a reference to it (a direct call with no argument, not executed), so
   `ext_klen` has a function block. Without a contract type the
   semantics may fix `int (void *)` as `ext_klen`'s type at the first
   call. The later call through `int (*)(char *)` is defined for the
   actual definition, but undefined against that type. fn-ptr F3e
   admitted the first call before #1404.
   expect: slice.call */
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
  return r - 2;
}
