/* Outside the slice (original work, Apache-2.0): a structure defined with
   GNU may_alias (Composite.mayAlias, lean-c-frontend#480), refused in the
   unit's table whether or not the unit accesses one (Slice.checkMayAlias).
   expect: slice.may-alias */
struct __attribute__((may_alias)) S { int a; };
int main(void) { return 0; }
