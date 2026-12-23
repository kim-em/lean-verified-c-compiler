/* Accepted (original work, Apache-2.0); issues #980, #1417 and #1135.
   The former strict witness of driver.alignof-function for an aligned
   attribute in parentheses around the function's name, where GCC ignores
   it (elsewhere in a declarator it may apply to another type): GCC
   11 and 14 give 1 for each of __alignof__(g), __alignof__(*g) and
   __alignof__(*&g). The lean-c-frontend at d4fe3bf7 applied the
   attribute and folded them to 32 and 64; the pinned one ignores it, as
   GCC does (lean-c-frontend#543), so the function is not aligned above 1
   and the driver's scan (Driver/GnuFold.lean) admits the queries. Each
   check sets a bit of the status when its value is not GCC's: the
   declarator's aligned(32) (bits 0 to 2), and aligned(1) (bits 3 to 5).
   expect-exit: 0 */
void (__attribute__((aligned(32))) g)(void);
void (__attribute__((aligned(1))) h)(void);
int main(void) {
  return (__alignof__(g) != 1) | (__alignof__(*g) != 1) << 1 | (__alignof__(*&g) != 1) << 2
    | (__alignof__(h) != 1) << 3 | (__alignof__(*h) != 1) << 4 | (__alignof__(*&h) != 1) << 5;
}
