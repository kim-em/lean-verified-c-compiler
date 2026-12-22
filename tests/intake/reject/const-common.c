/* Refused by the intake (original work, Apache-2.0; issue #1077): a
   common definition of a const type (here under the common attribute;
   -fcommon makes a tentative `const int x;` one too) is outside the
   slice, `Slice.checkGlobal`'s const-common refusal, its only refusal
   here (the lowering's `Lower.constCommonCheck` keeps the same refusal
   as a guard).
   expect: slice.const-common */
const int x __attribute__((common));
int main(void) { return x; }
