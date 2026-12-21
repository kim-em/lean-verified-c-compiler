/* Outside the slice: a feature query on GCC's may_alias (original work,
   Apache-2.0; decision 72, Driver.MayAliasAttr). lean-c-frontend's
   preprocessor answers __has_attribute(may_alias) with 0 and GCC with 1,
   so GCC keeps the attributed typedef, under which the read *p of x's
   bytes after set() is defined, while the driver's scan would see only
   the plain one (Codex round 3 of #1070).
   Checked by tests/run.sh (the query has no source position). */
#if __has_attribute(may_alias) && __has_attribute(may_alias)
typedef double D __attribute__((may_alias));
#else
typedef double D;
#endif
long x;
int flag;
static int set(void) { flag = 1; return 0; }
int main(void) {
  D *p = (D *)&x;
  return (x = 0x3ff0000000000000L, set()) + (flag && *p == 1.0);
}
