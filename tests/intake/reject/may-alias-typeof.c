/* Outside the slice: GCC's __may_alias__ in an attribute group nested in
   a __typeof__ operand (original work, Apache-2.0; decision 72,
   Driver.MayAliasAttr): the type E that results carries the attribute
   under GCC.
   expect: slice.may-alias */
typedef __typeof__((double __attribute__((__may_alias__)))0) E;
int main(void) { return 0; }
