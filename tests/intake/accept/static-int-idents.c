/* In the slice since milestone 12's RC-1 (original work, Apache-2.0;
   docs/design/REAL-CODE.md, section 4.2): identifiers in the static
   initialisers of integer objects, as real code writes them. lean-cc's
   scan of such an initialiser (Driver/BoolInit.lean) refuses only a
   conversion to _Bool spelled with _Bool, bool, typeof or a typedef name
   of _Bool; a cast to a typedef name of another integer type, an
   enumeration constant, an offsetof designator and a builtin the
   frontend folds pass, and the intake sees the folded constants. */
typedef unsigned short u16;
typedef long long i64;
enum { A = 3, B = 5 };
struct S { int pad; int m[2]; };
static u16 known[] = { (u16)0xd4b0, (u16)A };
static int order[2] = { A, B };
static unsigned long off = __builtin_offsetof(struct S, m[1]);
static unsigned swapped = __builtin_bswap32(1u);
int epoch(void) {
  static const i64 e = 24405875 * (i64)8640000;
  return e == 210866760000000LL;
}
int main(void) {
  return (known[0] != 0xd4b0) + (known[1] != 3) + (order[1] != 5)
    + (off != 2 * sizeof(int)) + (swapped != 16777216u) + !epoch();
}
