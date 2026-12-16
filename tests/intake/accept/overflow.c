/* In the slice since milestone 4 (original work, Apache-2.0): GCC's
   __builtin_add_overflow, __builtin_sub_overflow and
   __builtin_mul_overflow, on operands of the
   slice's integer types (at most 64 bits), storing to an unqualified
   object of one of the slice's integer types other than _Bool (GCC also
   refuses _Bool and enumerated objects; this slice also refuses volatile
   ones): the infinitely precise result, wrapped into the object's type,
   is stored, and the result is whether it did not fit. */
#include <limits.h>
int check(int i, unsigned u, long l, unsigned long ul) {
  int r;
  unsigned ur;
  long lr;
  unsigned long ulr;
  short sr;
  unsigned char cr;
  signed char scr;
  /* int */
  if (__builtin_add_overflow(i, 1, &r) || r != 8) return 1;
  if (!__builtin_add_overflow(INT_MAX, 1, &r) || r != INT_MIN) return 2;
  if (!__builtin_sub_overflow(INT_MIN, 1, &r) || r != INT_MAX) return 3;
  if (__builtin_sub_overflow(-i, INT_MAX - 6, &r) || r != INT_MIN) return 4;
  /* unsigned */
  if (!__builtin_sub_overflow(0u, 1u, &ur) || ur != UINT_MAX) return 5;
  if (!__builtin_add_overflow(u, u, &ur) || ur != 4294967294u) return 6;
  if (__builtin_sub_overflow(u, 5u, &ur) || ur != 4294967290u) return 7;
  /* A negative result does not fit an unsigned type, a large unsigned
     one does not fit a signed type. */
  if (!__builtin_sub_overflow(1, 2, &ur) || ur != UINT_MAX) return 8;
  if (!__builtin_add_overflow(u, 0, &r) || r != -1) return 9;
  /* long and unsigned long: the 64-bit cases need the high word. */
  if (!__builtin_add_overflow(LONG_MAX, 1L, &lr) || lr != LONG_MIN) return 10;
  if (!__builtin_sub_overflow(LONG_MIN, l, &lr) || lr != LONG_MAX) return 11;
  if (!__builtin_add_overflow(ul, ul, &ulr) || ulr != ULONG_MAX - 1) return 12;
  if (!__builtin_add_overflow(ul, 1, &ulr) || ulr != 0) return 13;
  if (__builtin_add_overflow(ul, -1, &ulr) || ulr != ULONG_MAX - 1) return 14;
  if (!__builtin_sub_overflow(0ul, ul, &ulr) || ulr != 1) return 15;
  if (__builtin_sub_overflow(ul, ul, &lr) || lr != 0) return 16;
  if (!__builtin_add_overflow(ul, 0, &lr) || lr != -1) return 17;
  if (__builtin_add_overflow(ul, LONG_MIN, &lr) || lr != LONG_MAX) return 18;
  if (!__builtin_sub_overflow(LONG_MIN, ul, &ulr) || ulr != (1ul << 63) + 1) return 19;
  if (__builtin_sub_overflow(LONG_MIN, LONG_MIN, &ulr) || ulr != 0) return 20;
  if (!__builtin_sub_overflow(l, ul, &lr) || lr != 2) return 21;
  /* Narrow objects. */
  if (!__builtin_add_overflow(i, 32761, &sr) || sr != -32768) return 22;
  if (__builtin_add_overflow(i, 32760, &sr) || sr != 32767) return 23;
  if (!__builtin_add_overflow(250, i, &cr) || cr != 1) return 24;
  if (__builtin_sub_overflow(255, 0, &cr) || cr != 255) return 25;
  if (!__builtin_sub_overflow(-128, i, &scr) || scr != 121) return 26;
  if (__builtin_sub_overflow((signed char)-100, (unsigned char)28, &scr) || scr != -128) return 27;
  /* The result is a _Bool. */
  if (!_Generic(__builtin_add_overflow(i, i, &r), _Bool: 1, default: 0)) return 28;
  /* The operands are evaluated once each, and the store is not in the
     result's footprint: storing to an operand is defined. */
  int x = 5;
  if (__builtin_add_overflow(x++, 1, &r) || r != 6) return 29;
  if (x != 6) return 30;
  int y = 3;
  y = __builtin_sub_overflow(y, 4, &y);
  if (y != 0) return 31;
  unsigned z = 3;
  z = __builtin_sub_overflow(z, 4u, &z) + 1;
  if (z != 2) return 32;
  /* The pointer operand is evaluated once, before the store. */
  int arr[3] = {0, 0, 0};
  int *p = arr;
  if (__builtin_add_overflow(1, 2, p++) || p != arr + 1) return 33;
  if (arr[0] != 3 || arr[1] != 0 || arr[2] != 0) return 34;
  /* Multiplication: at the 32-bit edges, a product of two words whose
     high word is nonzero, operands of each sign, and exact products that
     fit only an unsigned object. */
  if (__builtin_mul_overflow(i, 3, &r) || r != 21) return 35;
  if (!__builtin_mul_overflow(65536, 65536, &r) || r != 0) return 36;
  if (!__builtin_mul_overflow(-i, INT_MIN, &r) || r != INT_MIN) return 37;
  if (!__builtin_mul_overflow(ul, ul, &ulr) || ulr != 1) return 38;
  if (__builtin_mul_overflow(-l, LONG_MIN, &ulr) || ulr != 9223372036854775808ul) return 39;
  if (!__builtin_mul_overflow(ul, -1L, &lr) || lr != 1) return 40;
  if (__builtin_mul_overflow(-i, -i, &ur) || ur != 49) return 41;
  if (!__builtin_mul_overflow(u, 2u, &ur) || ur != 4294967294u) return 43;
  if (!__builtin_mul_overflow(-i, 1, &ur) || ur != 4294967289u) return 44;
  if (__builtin_mul_overflow(-4294967296L, 2147483648L, &lr) || lr != LONG_MIN) return 45;
  if (!__builtin_mul_overflow(LONG_MIN, LONG_MIN, &ulr) || ulr != 0) return 46;
  if (!__builtin_mul_overflow(200, 2, &cr) || cr != 144) return 47;
  /* Each argument of a multiplication is evaluated once, and the product
     of the original operands is stored through the original pointer. */
  int ma = 6, mb = 7;
  int mo[2] = {0, 0};
  int *mp = mo;
  if (__builtin_mul_overflow(ma++, mb++, mp++) || mp != mo + 1) return 48;
  if (ma != 7 || mb != 8 || mo[0] != 42 || mo[1] != 0) return 49;
  return 42;
}
int main(void) { return check(7, 4294967295u, 1L, 18446744073709551615ul); }
