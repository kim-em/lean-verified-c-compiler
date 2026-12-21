/* Outside the slice (original work, Apache-2.0): a may_alias type only as
   the target of a pointer cast, in no declaration: the access through it
   has a type outside the slice's qualifiers (Slice.sliceQuals), refused
   by the check of the expression (Slice.checkMayAlias names the
   declarations only).
   expect: slice.type */
typedef int __attribute__((may_alias)) A;
int x = 1;
int main(void) { return *(A *)&x - 1; }
