/* Refused (original work, Apache-2.0); issue #899, lean-c-frontend#462.
   GNU __alignof__ of the pointee of a pointer cast from long *: GCC 11
   and 14 and the pinned frontend all give 8, but the frontend folds
   casts of cast pointer offsets to another value than GCC's
   (__alignof__(*(char *)(long *)((char *)p + 8)) is 1, GCC 8), and the
   driver refuses every expression operand with a cast until that fix.
   This file moves back to accept when the lcf#462 fix is pinned (its
   control is tests/intake/driver-accept/alignof-no-comma.c, with no
   cast).
   expect: driver.alignof-expr */
long *p;
int main(void) { return __alignof__(*(char *)p); }
