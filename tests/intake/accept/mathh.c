/* In the first slice (original work, Apache-2.0): <math.h> defines static
   inline helpers on float and double (lean-c-frontend's classification
   macros), which the intake removes when the unit uses none of them. */
#include <math.h>
int f(int x) { return x + 1; }
