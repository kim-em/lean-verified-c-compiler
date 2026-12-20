/* Outside the slice (original work, Apache-2.0): fpclassify calls a
   static inline helper of lean-c-frontend's <math.h>, which the intake
   keeps, because it is used, and checks: its body's
   `#pragma STDC FENV_ROUND` is refused.
   expect: slice.pragma (header) */
#include <math.h>
int f(double x) { return fpclassify(x); }
