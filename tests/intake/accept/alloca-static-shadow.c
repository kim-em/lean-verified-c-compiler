/* Original work, Apache-2.0; lean-c-frontend#482 (in the pin since
   650ee909). A static definition named __builtin_alloca hides the
   builtin: a call of __builtin_alloca in its scope is an ordinary call of
   that function, not the frontend's alloca node, so neither the driver's
   frontend profile (class alloca) nor the intake (slice.builtin) refuses
   the unit. GCC calls the definition too, which returns a null pointer,
   so the program exits 0; the builtin would allocate, and exit 1. */
static void *__builtin_alloca(unsigned long n) { (void)n; return 0; }
int main(void) { return __builtin_alloca(16) != 0; }
