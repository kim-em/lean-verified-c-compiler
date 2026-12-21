/* Accepted (original work, Apache-2.0); PR #887 review round 3. a and b
   are two C names of the symbol "shared"; the pinned frontend folds
   &a == &b to unequal (s.n = 0), as GCC 14 does (GCC 11 refuses the
   initialiser as not constant, so this is not compared with the host's
   gcc). The driver's guard for lean-c-frontend#382 (driver.asm-shared-fold)
   is for units that use __builtin_constant_p, which this one does not.
   expect-exit: 0 */
int a __asm__("shared");
extern int b __asm__("shared");
static struct S { int n; } s = { (unsigned long)&a == (unsigned long)&b };
int main(void) { return s.n; }
