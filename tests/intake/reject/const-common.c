/* Refused by the intake (original work, Apache-2.0; issue #1077): a
   common definition of a const type (here under the common attribute;
   -fcommon makes `const enum E x;` one too) is outside the slice,
   `Slice.checkGlobal`'s const-common refusal (the lowering's
   `Lower.constCommonCheck` keeps the same refusal as a guard).
   expect: slice.const-common */
enum E { A, B };
const enum E x __attribute__((common));
int main(void) { return (int)x; }
