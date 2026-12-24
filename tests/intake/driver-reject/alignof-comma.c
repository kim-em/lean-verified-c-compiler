/* Refused (original work, Apache-2.0); PR #978 review round 3. The
   frontend at a467f1b8 folded this GNU __alignof__ from the comma's right
   operand only, to 8; GCC 11 and 14 give 1, the alignment of char, and
   so does the current pin (d4fe3bf7), which still folds other commas to
   a wrong value (alignof-comma-literal.c, alignof-comma-effect.c, #1417).
   The driver refuses a GNU __alignof__ whose operand has a comma until
   the frontend's fix. The control is tests/intake/driver-accept/alignof-no-comma.c.
   expect: driver.alignof-comma */
long *p;
int tick(void) { return 0; }
int main(void) { return __alignof__(*(char *)(tick(), p)); }
