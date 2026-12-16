/* Original work, Apache-2.0. A compound assignment whose right operand
   writes the left operand before a sequence point that precedes a GCC
   builtin, which GCC documents as a function, so sequenced as a call is
   (C17 6.5.17p2, 6.5.13p4, 6.5.14p4, 6.5.15p4, 6.5.2.2p10, 6.5.16.2p3):
   the sequence point orders the write before the builtin, and the
   compound assignment comes after it. So each is defined, and reads the
   left operand's new value. */
int main(void) {
  int x = 1;
  x += (x = 3, __builtin_popcount(15u));
  if (x != 7) return 1;
  x = 1;
  x += (x = 3) && __builtin_popcount(15u);
  if (x != 4) return 2;
  x = 1;
  x += (x = 0) || __builtin_popcount(15u);
  if (x != 1) return 3;
  x = 1;
  x += (x = 3) ? __builtin_popcount(15u) : 0;
  if (x != 7) return 4;
  int y = 1, z = 0;
  y += (y = 3, __builtin_add_overflow(1, 2, &z));
  if (y != 3 || z != 3) return 5;
  int w = 1, d = 0, s = 9;
  w += (w = 3, (__builtin_memcpy(&d, &s, sizeof d), 1));
  if (w != 4 || d != 9) return 6;
  return 42;
}
