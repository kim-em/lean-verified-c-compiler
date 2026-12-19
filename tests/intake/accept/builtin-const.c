/* In the slice since the LeanCFrontend repin (original work, Apache-2.0): a
   byte swap or bit count in a constant expression, which lean-c-frontend
   folds to a constant as GCC does, in an enumeration constant and in a
   case label. (lean-cc's own scan admits only enumeration constants,
   typedef names of integer types other than _Bool or an enumerated type,
   tags and offsetof members (outside a sizeof or alignof operand, which it skips,
   but for a unit with a scope hazard, BoolInit.scopeHazard, where it
   admits none; a _Generic controlling expression is scanned) as identifiers in the
   static initialiser of an integer object, so a byte-swap or bit-count call there is refused
   before the slice check.) */
enum { M = __builtin_bswap32(1u) };
int f(unsigned x) { switch (x) { case __builtin_popcount(3u): return 1; } return 0; }
int main(void) { return (int)((unsigned)M >> 24) + 2 * f(2u); }
