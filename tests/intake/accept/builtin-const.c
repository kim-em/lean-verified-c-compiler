/* In the slice since the LeanCFrontend repin (original work, Apache-2.0): a
   byte swap or bit count in a constant expression, which lean-c-frontend
   folds to a constant as GCC does, in an enumeration constant and in a
   case label. (In the static initialiser of an integer object one is
   accepted too since milestone 12's RC-1: static-int-idents.c.) */
enum { M = __builtin_bswap32(1u) };
int f(unsigned x) { switch (x) { case __builtin_popcount(3u): return 1; } return 0; }
int main(void) { return (int)((unsigned)M >> 24) + 2 * f(2u); }
