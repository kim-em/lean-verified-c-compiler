/* Outside the slice (original work, Apache-2.0; decision 72): the
   struct case of #1404 in one unit. A first direct call of the external
   `f` passes the file-scope `struct S`, a later call through a cast
   passes a block-scope `struct S` with other members. A foreign `f`
   taking a pointer to a `struct S` it only declares is compatible with
   both (C17 6.2.7p1), so both calls are defined; without a contract type
   the semantics reads `f`'s type in one home's table, the first call's
   choice, where the two `struct S` are distinct entries. The cast's type
   names a twin, refused (slice.fnptr-twin, Slice.checkTwins;
   docs/C-SEMANTICS.md, the home of an external definition).
   expect: slice.fnptr-twin */
struct S { int a; };
int f(struct S *);
int (*get_f(void))(void);
int main(void) {
  struct S s = {1};
  int r = f(&s);
  {
    struct S { long b; } t = {2};
    r = r + ((int (*)(struct S *))get_f())(&t);
  }
  return r;
}
