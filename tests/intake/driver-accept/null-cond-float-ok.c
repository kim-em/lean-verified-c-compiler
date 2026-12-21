/* In the slice (original work, Apache-2.0); issue #1121. Floating static
   initialisers the driver's check of a conditional that may form a
   pointer (Driver/BoolInit.lean, floatCondPtrs) admits: a conditional of
   floating constants, and sizeof with no conditional. Next to the
   refusals of tests/intake/driver-reject/null-cond-float-*.c.
   expect-exit: 6 */
static double d = 1 ? 2.0 : 3.0;
static double e = sizeof(int);
int main(void) { return (int)(d + e); }
