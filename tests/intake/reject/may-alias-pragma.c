/* Outside the slice: GCC's may_alias after a _Pragma inside the
   attribute group (original work, Apache-2.0; decision 72,
   Driver.MayAliasAttr): the driver scans the tokens after the pragmas
   are lifted out, as the parser reads them (C17 6.10.9).
   expect: slice.may-alias */
#define NOTE _Pragma("vendor thing")
typedef double D __attribute__((NOTE may_alias));
int main(void) { return 0; }
