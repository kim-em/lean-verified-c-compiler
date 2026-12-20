/* In the slice (original work, Apache-2.0); issue #844, v2. Array
   dimensions are elaborated in source order (lean-c-frontend#371): the
   packed enumeration in the first bound declares an inner `N` (2) that
   hides the file-scope `N` (1) before the second bound reads it (C17
   6.2.1p4, p7), so `x` is sizeof(char[1][2]), 2, as GCC gives. The
   frontend before #371 read the file-scope `N` (1).
   (`x` is automatic: a static initialiser with a scope hazard is the
   driver's refusal, driver.bool-init.) */
enum { N = 1 };
int f(void) {
    unsigned long x = sizeof(char[sizeof(enum __attribute__((packed, unused)) { N = 2 })][N]);
    return x;
}
int main(void) { return f(); }
