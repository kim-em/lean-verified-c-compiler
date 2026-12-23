/* Refused by the driver (original work, Apache-2.0); PR #887 review
   round 3 added it as accepted. a and b are two C names of the symbol
   "shared"; the unit does not use __builtin_constant_p, which the
   driver's guard for lean-c-frontend#382 (driver.asm-shared-fold, since
   retired with that fix) needed, so it was accepted then. It is refused
   because an integer member's initialiser names objects, which
   milestone 12's RC-1b (PR #848, issue #807) refuses: the
   pointer form, driver-accept/asm-shared-cond.c, keeps the accepted case.
   expect: driver.bool-init */
int a __asm__("shared");
extern int b __asm__("shared");
static struct S { int n; } s = { (unsigned long)&a == (unsigned long)&b };
int main(void) { return s.n; }
