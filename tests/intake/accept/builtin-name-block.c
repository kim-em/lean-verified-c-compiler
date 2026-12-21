/* In the slice (original work, Apache-2.0): block-scope identifiers
   without linkage that are GNU builtins' reserved names. They hide the
   builtin in their scope (C17 6.2.1p4), in GCC as in lean-cc, and name
   no symbol (fn-ptr F3a's twenty-fourth review). */
static int add40(int x) { return 40 + x; }
int main(void) {
  int (*__builtin_abs)(int) = add40;
  int __builtin_xyz = 2;
  enum { __builtin_e = 1 };
  return __builtin_abs(__builtin_xyz) - 42 + __builtin_e - 1;
}
