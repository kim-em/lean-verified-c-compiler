/* Original work, Apache-2.0; issue #1135. expect: driver.alignof-comma
   GNU __alignof__ of a char lvalue reached through a cast of a comma
   whose left operand is a compound literal with a constant initialiser
   ((int){0}, p): GCC 14 gives 1, and the pinned lean-c-frontend
   (d4fe3bf7) folds it to 8, the alignment of p's target, taking the
   literal for an operand without side effects (#1417 round 1). The
   driver refuses it by the comma in the operand
   (Driver/AlignofComma.lean); a literal initialised by a call gives 1
   in both. */
long x[2];
long *p = x;
int main(void) {
  return __alignof__(*(char *)((int){0}, p)) != 1;
}
