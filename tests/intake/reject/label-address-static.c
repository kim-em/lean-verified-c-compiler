/* Outside the slice (original work, Apache-2.0): a block-scope static
   object whose initialiser holds the addresses of labels (GNU, GCC
   manual, Labels as Values; the dispatch table of Lua's interpreter),
   whose flattened initialiser has an item of its own since
   kim-em/lean-c-frontend#283 (DataItem.labelAddr). The object records the
   function that declares it (GlobalVar.labelOwner), and the function's
   computed goto is outside the slice too (slice.computed-goto).
   expect: slice.label-address */
int f(int i) {
  static void *const t[] = { &&A, &&B };
  goto *t[i];
A:
  return 1;
B:
  return 2;
}
