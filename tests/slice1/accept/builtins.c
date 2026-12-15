/* In the slice since milestone 4 (original work, Apache-2.0): GCC's byte
   swaps and bit counts of each width, with their exact result types,
   __builtin_unreachable on a path not taken, and __builtin_expect,
   __builtin_constant_p and offsetof, which the frontend elaborates to a
   conversion and to constants. */
struct s { char c; int i; long l; };
int check(unsigned x, unsigned long y) {
  if (__builtin_bswap16((unsigned short)x) != 0x7856) return 1;
  if (__builtin_bswap32(x) != 0x78563412u) return 2;
  if (__builtin_bswap64(y) != 0x0807060504030201ul) return 3;
  if (__builtin_bswap16((unsigned short)0x00ffu) != 0xff00) return 4;
  if (__builtin_clz(x) != 3) return 5;
  if (__builtin_clzl(y) != 7) return 6;
  if (__builtin_clzll(1ull) != 63) return 7;
  if (__builtin_clz(~0u) != 0) return 8;
  if (__builtin_ctz(x) != 3) return 9;
  if (__builtin_ctzl(y << 4) != 7) return 10;
  if (__builtin_ctzll(1ull << 63) != 63) return 11;
  if (__builtin_ctz(1u) != 0) return 12;
  if (__builtin_popcount(x) != 13) return 13;
  if (__builtin_popcountl(y) != 13) return 14;
  if (__builtin_popcountll(~0ull) != 64) return 15;
  if (__builtin_popcount(0u) != 0) return 16;
  /* The operand converts to the builtin's unsigned type first. */
  if (__builtin_popcount(-1) != 32) return 17;
  if (__builtin_clzl(x) != 35) return 18;
  if (__builtin_expect(x == 0, 0))
    __builtin_unreachable();
  if (__builtin_expect(x, 1) != 0x12345678) return 19;
  if (!__builtin_constant_p(3)) return 20;
  if (__builtin_offsetof(struct s, l) != 8) return 21;
  /* A builtin returns like a call (C17 6.5.2.2p10): the increment is
     sequenced before the assignment's store, so this is defined. */
  int z = 7;
  z = __builtin_popcount(z++);
  if (z != 3) return 22;
  /* The result types are fixed: a byte swap's is its parameter type
     (unsigned long for bswap64), a count's is int. _Generic matches the
     exact type, with no promotion (C17 6.5.1.1p2). */
  /* Each argument has another type than the result, and converts to the
     parameter type: the result type is the builtin's, not the
     argument's. */
  unsigned long long yy = y;
  if (!_Generic(__builtin_bswap16(x), unsigned short: 1, default: 0)) return 23;
  if (!_Generic(__builtin_bswap32(y), unsigned int: 1, default: 0)) return 24;
  if (!_Generic(__builtin_bswap64(yy), unsigned long: 1, default: 0)) return 25;
  if (!_Generic(__builtin_clzll(1u), int: 1, default: 0)) return 26;
  if (!_Generic(__builtin_popcountl(yy), int: 1, default: 0)) return 27;
  /* sizeof does not evaluate its operand (C17 6.5.3.4p2), so clz of zero
     is fine there; nor does a _Generic its controlling expression
     (6.5.1.1p3), so neither increment of w happens. */
  if (sizeof(__builtin_clz(0)) != sizeof(int)) return 28;
  int w = 5;
  if (sizeof(__builtin_popcount(w++)) != sizeof(int)) return 29;
  if (!_Generic(__builtin_ctz(w++), int: 1, default: 0)) return 30;
  if (w != 5) return 31;
  return 42;
}
int main(void) { return check(0x12345678u, 0x0102030405060708ul); }
