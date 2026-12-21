/* Outside the slice: GCC's may_alias type attribute, which the pinned
   lean-c-frontend discards (original work, Apache-2.0; decision 72,
   Driver.MayAliasAttr). A D lvalue may read x's bytes under GCC, which
   exempts D from C17 6.5p7. If set() runs between the store x = 0L and
   the read *p, it orders them (6.5.2.2p10) and the read is defined under
   GCC. Without the attribute D is a plain double, and the effective type
   rule (Slice.typeMayAlias) would keep *p apart from x and admit the
   expression. The semantics treats that execution's two accesses to x
   as unsequenced.
   expect: slice.may-alias */
typedef double D __attribute__((may_alias));
long x;
int flag;
static int set(void) { flag = 1; return 0; }
int main(void) {
  D *p = (D *)&x;
  return (x = 0L, set()) + (flag && *p != 0.0);
}
