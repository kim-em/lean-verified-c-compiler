/* Outside the first slice (original work, Apache-2.0): fpclassify calls a
   static inline helper of lean-c-frontend's <math.h> on double, which the
   intake keeps, because it is used, and checks.
   expect: slice1.type */
#include <math.h>
int f(double x) { return fpclassify(x); }
