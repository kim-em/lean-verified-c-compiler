/* In the slice since milestone 12's RC-1 (original work, Apache-2.0;
   the milestone 12 plan, PR #777; issue #54): identifiers in the static
   initialisers of integer objects, as real code writes them. lean-cc's
   scan of such an initialiser (Driver/BoolInit.lean) admits an
   enumeration constant, a typedef name of an integer type other than
   _Bool or an enumerated type (in a cast), a tag and an offsetof member designator, and
   forms no pointer value outside an unevaluated operand but the string
   operand of a comma operator (a token rule: Driver/BoolInit.lean); the intake
   sees the folded constants. */
typedef unsigned short u16;
typedef long long i64;
typedef unsigned int u32;
enum { A = 3, B = 5 };
struct S { int pad; int m[2]; };
struct T { int q; struct S s; };
static u16 known[] = { (u16)0xd4b0, (u16)A };
static int order[2] = { A, B };
static unsigned char modes[3] = { [B - 3] = A, [0] = ((A)<<4) | (B), B };
static const u32 masks[1] = { (u32)((2 == 0x80 ? 0x40u - 2 : 0u - 1) << 23) };
static unsigned long off[2] = { __builtin_offsetof(struct S, m), __builtin_offsetof(struct T, s.m) };
int epoch(void) {
  static const i64 e = 24405875 * (i64)8640000;
  return e == 210866760000000LL;
}
int main(void) {
  return (known[0] != 0xd4b0) + (known[1] != 3) + (order[0] != 3) + (order[1] != 5)
    + (modes[0] != 0x35) + (modes[1] != 5) + (modes[2] != 3) + (masks[0] != 0xff800000u)
    + (off[0] != sizeof(int)) + (off[1] != 2 * sizeof(int)) + !epoch();
}
