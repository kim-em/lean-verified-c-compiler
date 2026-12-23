/* A stand-in fetched record's unit (original work, Apache-2.0). It
   includes <math.h>, which the frontend supplies in part from its own
   headers (a system file named under <cfrontend-include>). */
#include <math.h>
#include "lib.h"

#ifndef SCALE
#error "the row's defines give SCALE"
#endif
int lib_scale(int x) { return x * SCALE + (int)fabs(0.0); }
