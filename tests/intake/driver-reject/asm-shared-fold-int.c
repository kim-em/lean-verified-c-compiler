/* Refused by the driver (original work, Apache-2.0); PR #887 review
   round 3, under the temporary guard for lean-c-frontend#382, which is
   broader than the defect. Not a defect itself: GCC 14 accepts this,
   s.n = 0, as the pinned frontend does (GCC 11 refuses it). When the
   guard is lifted, this becomes an accept fixture.
   expect: driver.asm-shared-fold */
int a __asm__("shared");
extern int b __asm__("shared");
static struct S { int n; } s = { (unsigned long)&a == (unsigned long)&b };
int main(void) { return s.n; }
