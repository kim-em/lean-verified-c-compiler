/* Original work, Apache-2.0; issue #1135. expect: driver.alignof-comma
   GNU __alignof__ of a char lvalue reached through a cast of a pointer
   compound assignment whose offset is a comma with a side effect
   (p += (i++, 0)): GCC 14 gives 1 (and so for -=, (i++, 1), (f(), 0)),
   and the pinned lean-c-frontend (d4fe3bf7) folds it to 8 (#1417 round
   1). The driver refuses it by the comma in the operand
   (Driver/AlignofComma.lean), before the assignment scan; the
   side-effect-free offset (i, 0) gives 8 in both. */
long x[2];
long *p = x;
int i;
int main(void) {
  return __alignof__(*(char *)(p += (i++, 0))) != 1;
}
