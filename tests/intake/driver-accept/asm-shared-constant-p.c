/* Accepted (original work, Apache-2.0); PR #887 review round 3,
   lean-c-frontend#382. a and b are two C names of the symbol "shared";
   the frontend folds the __builtin_constant_p below to 0, as GCC 14 does
   (it was 1 before the frontend's fix, which the driver refused,
   driver.asm-shared-fold, until the pin included it). The operand is not
   evaluated.
   expect-exit: 0 */
int a __asm__("shared");
extern int b __asm__("shared");
int x;
int main(void) { return __builtin_constant_p((&a == &b) ? (double)x : 1.0); }
