/* Refused by the driver (original work, Apache-2.0); PR #887 review
   round 3, lean-c-frontend#382. The pinned frontend folds the
   __builtin_constant_p below to 1, discarding the read of x, because it
   takes a and b, two C names of the symbol "shared", for different
   objects; GCC 14 gives 0. Until the frontend's fix, the driver refuses
   every unit with such names that uses __builtin_constant_p (a temporary
   guard, broader than the defect).
   expect: driver.asm-shared-fold */
int a __asm__("shared");
extern int b __asm__("shared");
int x;
int main(void) { return __builtin_constant_p((&a == &b) ? (double)x : 1.0); }
