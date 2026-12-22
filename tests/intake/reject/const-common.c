/* Refused by the lowering (original work, Apache-2.0; issue #1077):
   a common definition of a const type (here under the common
   attribute; -fcommon makes `const enum E x;` one too) is outside the
   slice, `Lower.constCommonCheck`. Pending: the slice refuses every
   common today (slice.global); stage 4c-3, which admits commons, moves
   the refusal into Slice.checkGlobal and this file into reject/.
   expect: lower.const-common */
enum E { A, B };
const enum E x __attribute__((common));
int main(void) { return (int)x; }
